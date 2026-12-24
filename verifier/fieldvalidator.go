package verifier

import (
	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// fieldValidation is the result, validity, approximation, and
// unverified-entry conditions of validating a field value.
type fieldValidation struct {
	value, isValid, isApproximate *smt.Term
	// mayHaveUnverifiedEntry holds when the value may contain a container
	// entry whose conversion to its static type wasn't verified.
	mayHaveUnverifiedEntry *smt.Term
}

func approxValidation(c *smt.Context, value, isValid, isApproximate *smt.Term) fieldValidation {
	return fieldValidation{value, isValid, isApproximate, c.MkFalse()}
}

func exactValidation(c *smt.Context, value, isValid *smt.Term) fieldValidation {
	return approxValidation(c, value, isValid, c.MkFalse())
}

var (
	dynListType      = types.NewListType(types.DynType)
	stringDynMapType = types.NewMapType(types.StringType, types.DynType)
	dynMapType       = types.NewMapType(types.DynType, types.DynType)
)

const jsonConversionReason = "converting values to JSON"

// fieldValidator validates values written to struct fields.
type fieldValidator struct {
	x  *translationContext
	c  *smt.Context
	ts *TypeSystem
	cv *containerValidator
}

func newFieldValidator(x *translationContext) *fieldValidator {
	fv := &fieldValidator{x: x, c: x.c, ts: x.ts}
	fv.cv = &containerValidator{x: x, c: x.c, ts: x.ts, validate: func(t *types.Type, r fieldRules, val *smt.Term, known *types.Type, valExpr ast.Expr, guard *smt.Term) fieldValidation {
		return fv.validateFieldValue(t, r, fv.targetOf(val, valExpr, known), guard)
	}}
	return fv
}

type validationTarget struct {
	val        *smt.Term
	guaranteed *types.Type
	valExpr    ast.Expr // nil if unknown
}

// isDirectlyAssignable reports whether every value guaranteed to have actual
// is assignable to target without element validation (and without JSON
// representation conversion when unchangedInJSON).
func isDirectlyAssignable(actual, target *types.Type, unchangedInJSON bool) bool {
	if isDynKind(target.Kind()) {
		k := actual.Kind()
		var scalar bool
		if unchangedInJSON && target.Kind() == types.DynKind {
			scalar = (k == types.BoolKind || k == types.DoubleKind || k == types.StringKind) && !isEnumType(actual)
		} else {
			scalar = isPrimitiveKind(k)
		}
		return scalar || isDirectlyAssignable(actual, dynListType, unchangedInJSON) ||
			isDirectlyAssignable(actual, stringDynMapType, unchangedInJSON)
	}
	if isNullable(target) {
		return typeEquals(actual, nullableTarget(target))
	}
	if target.Kind() == types.ListKind {
		return actual.Kind() == types.ListKind && isDirectlyAssignable(listElemType(actual), listElemType(target), unchangedInJSON)
	}
	if target.Kind() == types.MapKind {
		return actual.Kind() == types.MapKind && typeEquals(mapKeyType(actual), mapKeyType(target)) &&
			isDirectlyAssignable(mapValueType(actual), mapValueType(target), unchangedInJSON)
	}
	return typeEquals(actual, target)
}

func (fv *fieldValidator) targetOf(val *smt.Term, valExpr ast.Expr, fallback *types.Type) validationTarget {
	g := fallback
	if valExpr != nil && valExpr.Kind() == ast.IdentKind {
		if v, ok := fv.x.lookupSymbol(valExpr.AsIdent()); ok {
			g = fv.x.guaranteedType(v.z3)
		}
	}
	return validationTarget{val, g, valExpr}
}

func (fv *fieldValidator) validateStructEntry(fieldType *types.Type, rules fieldRules, fe ast.StructField, entry structEntry) fieldValidation {
	var valExpr ast.Expr
	if !fe.IsOptional() {
		valExpr = fe.Value()
	}
	return fv.validateFieldValue(fieldType, rules, fv.targetOf(entry.value, valExpr, fv.x.guaranteedType(entry.value)), entry.hasValue)
}

func (fv *fieldValidator) validateFieldValue(fieldType *types.Type, rules fieldRules, t validationTarget, guard *smt.Term) fieldValidation {
	switch {
	case isDynKind(fieldType.Kind()):
		return fv.validateDynamicValue(fieldType, rules, t, guard)
	case fieldType.Kind() == types.ListKind:
		return fv.cv.validateList(fieldType, rules, t.val, t.valExpr, t.guaranteed, guard)
	case fieldType.Kind() == types.MapKind:
		return fv.cv.validateMap(fieldType, rules, t.val, t.valExpr, t.guaranteed, guard)
	}
	return fv.validateScalarField(fieldType, rules, t.val, guard)
}

func (fv *fieldValidator) validateScalarField(fieldType *types.Type, rules fieldRules, val, guard *smt.Term) fieldValidation {
	c, ts := fv.c, fv.ts
	validType := fv.x.tcg.forType(val, fieldType)
	baseValid := validType
	nullApprox := c.MkFalse()
	if rules.acceptsNullAsUnset(fieldType) {
		baseValid = c.MkOr(ts.IsNull(val), validType)
	} else if rules.approximatesNullField(fieldType) {
		isNull := ts.IsNull(val)
		baseValid = c.MkOr(validType, c.MkAnd(isNull, c.MkFreshConst("!accepts_null", c.BoolSort())))
		nullApprox = fv.x.recordApproximation(unmodeledPresenceReason, MkAndFlattened(c, guard, isNull))
	}
	r, ok := rules.applyScalarRule(val, guard)
	if !ok {
		return approxValidation(c, val, baseValid, nullApprox)
	}
	return approxValidation(c, r.value, MkAndFlattened(c, baseValid, r.isValid), MkOrFlattened(c, nullApprox, r.isApproximate))
}

func (fv *fieldValidator) validateDynamicValue(fieldType *types.Type, rules fieldRules, t validationTarget, guard *smt.Term) fieldValidation {
	c, ts := fv.c, fv.ts
	toJSON := rules.convertsToJSON()
	if toJSON && t.valExpr != nil && (t.valExpr.Kind() == ast.ListKind || t.valExpr.Kind() == ast.MapKind) {
		target := stringDynMapType
		if t.valExpr.Kind() == ast.ListKind {
			target = dynListType
		}
		return fv.validateFieldValue(target, jsonRules, t, guard)
	}
	val := t.val
	if isDirectlyAssignable(t.guaranteed, fieldType, toJSON) {
		return exactValidation(c, val, c.MkTrue())
	}
	allowAnyMessage := fieldType.Kind() == types.AnyKind
	if name, ok := structMessageName(t); ok {
		isEmpty := name == emptyMessage
		isFieldMask := name == fieldMaskMessage
		isJSONConvertible := isJSONWkt(name) || isEmpty || isFieldMask
		if isJSONConvertible || !isWellKnownType(name) {
			if toJSON && (isEmpty || (!allowAnyMessage && isFieldMask)) {
				return approxValidation(c, fv.convertedJSONValue(val), c.MkTrue(), fv.x.recordApproximation(jsonConversionReason, guard))
			}
			return exactValidation(c, val, c.MkBool(allowAnyMessage || isJSONConvertible))
		}
	}
	// Matching Empty/FieldMask message type names here times out the solver, so approximate.
	isMsg := c.MkFalse()
	if !allowAnyMessage {
		isMsg = ts.IsMessage(val)
	}
	isUnmodeledKind := MkOrFlattened(c, ts.IsList(val), ts.IsMap(val), isMsg)
	isConverted := c.MkFalse()
	if toJSON {
		if allowAnyMessage {
			isConverted = c.MkAnd(ts.IsMessage(val), c.MkEq(ts.GetMsgTypeName(ts.GetMessageRef(val)), MkZ3String(c, emptyMessage)))
		} else {
			isConverted = MkOrFlattened(c, ts.IsInt(val), ts.IsUint(val), ts.IsBytes(val), ts.IsTimestamp(val), ts.IsDuration(val))
		}
	}
	isValid := c.MkTrue()
	if !isDirectlyAssignable(t.guaranteed, fieldType, false) {
		isValid = c.MkAnd(c.MkNot(c.MkOr(ts.IsType(val), ts.IsOptional(val))),
			c.MkImplies(isUnmodeledKind, c.MkFreshConst("!valid_dyn_value", c.BoolSort())))
	}
	isApprox := MkOrFlattened(c,
		fv.x.recordApproximation("nested lists, maps and messages inside dyn or any fields", MkAndFlattened(c, guard, isUnmodeledKind)),
		fv.x.recordApproximation(jsonConversionReason, MkAndFlattened(c, guard, isConverted)))
	stored := val
	if toJSON {
		needsConversion := MkOrFlattened(c, isUnmodeledKind, isConverted)
		// Bind behind a fresh constant under guard so seq.++ doesn't lift ITE branches across slots.
		stored = c.MkFreshConst("!json_val", ts.celValueSort)
		fv.x.addConstraint(c.MkImplies(guard, c.MkEq(stored, c.MkITE(needsConversion, fv.convertedJSONValue(val), val))))
	}
	return approxValidation(c, stored, isValid, isApprox)
}

func (fv *fieldValidator) convertedJSONValue(val *smt.Term) *smt.Term {
	s := fv.ts.celValueSort
	return fv.c.MkApp(fv.ts.InternFuncDecl("!json_value", []*smt.Sort{s}, s), val)
}

func structMessageName(t validationTarget) (string, bool) {
	if t.valExpr != nil && t.valExpr.Kind() == ast.StructKind {
		return t.valExpr.AsStruct().TypeName(), true
	}
	if t.guaranteed.Kind() == types.StructKind {
		return t.guaranteed.TypeName(), true
	}
	return "", false
}

func isJSONWkt(name string) bool {
	return name == valueMessage || name == listValueMessage || name == structMessage
}

// containerValidator validates the entries of lists and maps written to fields.
type containerValidator struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	validate func(t *types.Type, r fieldRules, val *smt.Term, known *types.Type, valExpr ast.Expr, guard *smt.Term) fieldValidation
}

func (cv *containerValidator) validateList(listType *types.Type, rules fieldRules, val *smt.Term, valExpr ast.Expr, guaranteed *types.Type, guard *smt.Term) fieldValidation {
	c, ts := cv.c, cv.ts
	isList := ts.IsList(val)
	elemType := listElemType(listType)
	toJSON := rules.convertsToJSON()
	elemRules := rules.listElement()
	if isDirectlyAssignable(guaranteed, listType, toJSON) && !elemRules.hasScalarRule() {
		return exactValidation(c, val, isList)
	}
	var listExpr ast.Expr
	if valExpr != nil && valExpr.Kind() == ast.ListKind {
		listExpr = valExpr
	}
	var entryExprs []ast.Expr
	if listExpr != nil && len(listExpr.AsList().OptionalIndices()) == 0 {
		entryExprs = listExpr.AsList().Elements()
	}
	knownItem := types.DynType
	if guaranteed.Kind() == types.ListKind {
		knownItem = listElemType(guaranteed)
	}
	pruneNulls := shouldPruneNulls(rules, elemType, knownItem)
	limit := cv.x.unrollLimit
	if listExpr != nil {
		limit = len(listExpr.AsList().Elements())
	}
	active := MkAndFlattened(c, guard, isList)
	origSeq := ts.GetSeq(ts.GetListRef(val))
	origLen := c.MkLength(origSeq)
	acc := cv.newAccumulator(isList, active)
	rb := cv.newRebuilder()
	for i := 0; i < limit; i++ {
		inBounds := c.MkTrue()
		if len(entryExprs) == 0 {
			inBounds = c.MkLt(c.MkInt(int64(i)), origLen)
		}
		elem := c.MkNth(origSeq, c.MkInt(int64(i)))
		nonNull := c.MkTrue()
		if pruneNulls {
			nonNull = cv.nonNullCheck(entryExprs, i, elem)
		}
		entryInBounds := MkAndFlattened(c, inBounds, nonNull)
		entryActive := MkAndFlattened(c, active, entryInBounds)
		r := cv.validate(elemType, elemRules, elem, knownItem, entryExprAt(entryExprs, i), entryActive)
		acc.record(entryInBounds, r, elemRules, elem)
		if toJSON {
			rb.appendList(entryInBounds, r.value)
		}
	}
	pastLimit := cv.pastLimit(listExpr, origLen)
	result := val
	if toJSON {
		result = rb.finishList(active, pastLimit, !pruneNulls, origSeq)
	}
	validTail := isDirectlyAssignable(guaranteed, listType, false) && !elemRules.hasScalarRule()
	_, unverified := elemRules.unverifiedContainerEntry(val)
	return acc.finish(result, pastLimit, validTail, unverified)
}

func (cv *containerValidator) validateMap(mapType *types.Type, rules fieldRules, val *smt.Term, valExpr ast.Expr, guaranteed *types.Type, guard *smt.Term) fieldValidation {
	c, ts := cv.c, cv.ts
	isMap := ts.IsMap(val)
	keyType, elemType := mapKeyType(mapType), mapValueType(mapType)
	gm := dynMapType
	if guaranteed.Kind() == types.MapKind {
		gm = guaranteed
	}
	toJSON := rules.convertsToJSON()
	keyRules, valueRules := rules.mapKey(), rules.mapValue()
	needsKeyCheck := !typeEquals(mapKeyType(gm), keyType) || keyRules.hasScalarRule()
	needsElemCheck := !isDirectlyAssignable(mapValueType(gm), elemType, toJSON) || valueRules.hasScalarRule()
	if !needsKeyCheck && !needsElemCheck {
		return exactValidation(c, val, isMap)
	}
	var mapExpr ast.Expr
	if valExpr != nil && valExpr.Kind() == ast.MapKind {
		mapExpr = valExpr
	}
	var entryExprs []ast.Expr
	if mapExpr != nil && !hasOptionalEntry(mapExpr) {
		for _, en := range mapExpr.AsMap().Entries() {
			entryExprs = append(entryExprs, en.AsMapEntry().Value())
		}
	}
	knownItem := mapValueType(gm)
	pruneNulls := needsElemCheck && shouldPruneNulls(rules, elemType, knownItem)
	rebuild := needsElemCheck && toJSON
	limit := cv.x.unrollLimit
	if mapExpr != nil {
		limit = len(mapExpr.AsMap().Entries())
	}
	active := MkAndFlattened(c, guard, isMap)
	if mapExpr == nil {
		cv.x.addConstraint(c.MkImplies(active, cv.x.tcg.forType(val, dynMapType)))
	}
	origRef := ts.GetMapRef(val)
	origSeq := ts.GetMapKeys(origRef)
	origLen := c.MkLength(origSeq)
	origPresence := ts.GetMapPresence(origRef)
	origValues := ts.GetMapValues(origRef)
	acc := cv.newAccumulator(isMap, active)
	rb := cv.newRebuilder()
	for i := 0; i < limit; i++ {
		inBounds := c.MkTrue()
		if len(entryExprs) == 0 {
			inBounds = c.MkLt(c.MkInt(int64(i)), origLen)
		}
		activeEntry := MkAndFlattened(c, active, inBounds)
		key := c.MkNth(origSeq, c.MkInt(int64(i)))
		cv.x.addConstraint(c.MkImplies(activeEntry, c.MkSelect(origPresence, key)))
		entryVal := c.MkSelect(origValues, key)
		nonNull := c.MkTrue()
		if pruneNulls {
			nonNull = cv.nonNullCheck(entryExprs, i, entryVal)
		}
		entryInBounds := MkAndFlattened(c, inBounds, nonNull)
		entryActive := MkAndFlattened(c, active, entryInBounds)
		if needsKeyCheck {
			r := cv.validate(keyType, keyRules, key, mapKeyType(gm), nil, entryActive)
			acc.record(entryInBounds, r, keyRules, key)
		}
		if needsElemCheck {
			r := cv.validate(elemType, valueRules, entryVal, knownItem, entryExprAt(entryExprs, i), entryActive)
			acc.record(entryInBounds, r, valueRules, entryVal)
			if toJSON {
				rb.appendMap(entryInBounds, key, r.value, pruneNulls)
			}
		}
	}
	pastLimit := cv.pastLimit(mapExpr, origLen)
	result := val
	if rebuild {
		result = rb.finishMap(active, pastLimit, pruneNulls, origSeq, origPresence)
	}
	validTail := isDirectlyAssignable(guaranteed, mapType, false) && !keyRules.hasScalarRule() && !valueRules.hasScalarRule()
	_, ku := keyRules.unverifiedContainerEntry(val)
	_, vu := valueRules.unverifiedContainerEntry(val)
	return acc.finish(result, pastLimit, validTail, (needsKeyCheck && ku) || (needsElemCheck && vu))
}

func shouldPruneNulls(rules fieldRules, elemType, knownItem *types.Type) bool {
	return rules.prunesNullElements() && !isDynKind(elemType.Kind()) &&
		(isDynKind(knownItem.Kind()) || isNullable(knownItem))
}

func (cv *containerValidator) pastLimit(containerExpr ast.Expr, origLen *smt.Term) *smt.Term {
	if containerExpr != nil {
		return cv.c.MkFalse()
	}
	return cv.c.MkGt(origLen, cv.c.MkInt(int64(cv.x.unrollLimit)))
}

func (cv *containerValidator) nonNullCheck(entryExprs []ast.Expr, i int, val *smt.Term) *smt.Term {
	if len(entryExprs) > 0 && !entryMayBeNull(entryExprs[i]) {
		return cv.c.MkTrue()
	}
	return cv.c.MkNot(cv.ts.IsNull(val))
}

// entryExprAt assumes list/map translation preserves element/entry index
// correspondence (no optional entries or duplicate map keys).
func entryExprAt(entryExprs []ast.Expr, i int) ast.Expr {
	if len(entryExprs) == 0 {
		return nil
	}
	return entryExprs[i]
}

func entryMayBeNull(e ast.Expr) bool {
	switch e.Kind() {
	case ast.LiteralKind:
		_, isNull := e.AsLiteral().(types.Null)
		return isNull
	case ast.ListKind, ast.MapKind:
		return false
	case ast.StructKind:
		return e.AsStruct().TypeName() == valueMessage
	}
	return true
}

// validationAccumulator accumulates per-entry validity, approximation, and
// unverified-conversion terms across a container's unrolled entries.
type validationAccumulator struct {
	cv                                                 *containerValidator
	active                                             *smt.Term
	validChecks, definitelyInvalid, approx, unverified []*smt.Term
}

func (cv *containerValidator) newAccumulator(isContainer, active *smt.Term) *validationAccumulator {
	return &validationAccumulator{cv: cv, active: active, validChecks: []*smt.Term{isContainer}}
}

func (a *validationAccumulator) record(inBounds *smt.Term, r fieldValidation, rules fieldRules, entryVal *smt.Term) {
	c, x := a.cv.c, a.cv.x
	valid, approx := r.isValid, r.isApproximate
	if cond, ok := rules.unverifiedContainerEntry(entryVal); ok {
		unverified := MkAndFlattened(c, c.MkNot(valid), MkNotFlattened(c, approx), cond)
		if !c.Simplify(unverified).IsFalse() {
			recorded := x.recordApproximation("unverified protobuf container entry conversions", unverified)
			approx = MkOrFlattened(c, approx, recorded)
			a.unverified = append(a.unverified, MkAndFlattened(c, a.active, inBounds, recorded))
			valid = c.MkOr(valid, c.MkAnd(unverified, c.MkFreshConst("!valid_entry", c.BoolSort())))
		}
	}
	a.validChecks = append(a.validChecks, c.MkImplies(inBounds, valid))
	a.definitelyInvalid = append(a.definitelyInvalid, MkAndFlattened(c, inBounds, c.MkNot(valid), MkNotFlattened(c, approx)))
	a.approx = append(a.approx, MkAndFlattened(c, inBounds, approx))
}

func (a *validationAccumulator) finish(result, pastLimit *smt.Term, validTail, mayHaveUnverified bool) fieldValidation {
	c, x := a.cv.c, a.cv.x
	if !pastLimit.IsFalse() && !validTail {
		a.validChecks = append(a.validChecks, c.MkImplies(pastLimit, c.MkFreshConst("!valid_tail", c.BoolSort())))
	}
	pastLimitTerm := x.recordUnrollLimitApproximation(MkAndFlattened(c, a.active, pastLimit))
	a.approx = append(a.approx, pastLimitTerm)
	if mayHaveUnverified {
		a.unverified = append(a.unverified, pastLimitTerm)
	}
	isApprox := MkAndFlattened(c, MkNotFlattened(c, MkOrFlattened(c, a.definitelyInvalid...)), MkOrFlattened(c, a.approx...))
	return fieldValidation{result, MkAndFlattened(c, a.validChecks...), isApprox, MkOrFlattened(c, a.unverified...)}
}

// containerRebuilder rebuilds a container from its converted entries.
type containerRebuilder struct {
	cv                    *containerValidator
	seq, presence, values *smt.Term
	kept                  []*smt.Term
}

func (cv *containerValidator) newRebuilder() *containerRebuilder {
	c, ts := cv.c, cv.ts
	return &containerRebuilder{cv: cv,
		seq:      c.MkEmptySeq(c.SeqSort(ts.celValueSort)),
		presence: c.MkConstArray(ts.celValueSort, c.MkFalse()),
		values:   c.MkConstArray(ts.celValueSort, ts.MkUnknown()),
	}
}

func (r *containerRebuilder) keep(cond, whenKept, cur *smt.Term) *smt.Term {
	if cond.IsTrue() {
		return whenKept
	}
	return r.cv.c.MkITE(cond, whenKept, cur)
}

func (r *containerRebuilder) appendList(entryInBounds, elem *smt.Term) {
	c, ts := r.cv.c, r.cv.ts
	s := c.Simplify(entryInBounds)
	if s.IsFalse() {
		return
	}
	r.kept = append(r.kept, elem)
	r.seq = r.keep(s, ts.MkConcatSafe(r.seq, c.MkUnit(elem)), r.seq)
}

func (r *containerRebuilder) appendMap(entryInBounds, key, val *smt.Term, rebuildKeys bool) {
	c, ts := r.cv.c, r.cv.ts
	s := c.Simplify(entryInBounds)
	if s.IsFalse() {
		return
	}
	r.kept = append(r.kept, val)
	if rebuildKeys {
		r.seq = r.keep(s, ts.MkConcatSafe(r.seq, c.MkUnit(key)), r.seq)
		r.presence = r.keep(s, c.MkStore(r.presence, key, c.MkTrue()), r.presence)
	}
	r.values = r.keep(s, c.MkStore(r.values, key, val), r.values)
}

func (r *containerRebuilder) finishList(active, pastLimit *smt.Term, preserveLength bool, origSeq *smt.Term) *smt.Term {
	c, ts := r.cv.c, r.cv.ts
	ref := ts.MkListRefConst("!rebuilt_list")
	seqRef := ts.GetSeq(ref)
	rebuilt := ts.WrapList(ref)
	r.finish(rebuilt, seqRef, c.MkEq(seqRef, r.seq), active, pastLimit, preserveLength, origSeq)
	return rebuilt
}

func (r *containerRebuilder) finishMap(active, pastLimit *smt.Term, pruneNulls bool, origSeq, origPresence *smt.Term) *smt.Term {
	c, ts := r.cv.c, r.cv.ts
	ref := ts.MkMapRefConst("!rebuilt_map")
	keysRef := ts.GetMapKeys(ref)
	// Reuse origSeq/origPresence when not pruning nulls to avoid nested seq.++ solver timeouts.
	seq, presence := origSeq, origPresence
	if pruneNulls {
		seq, presence = r.seq, r.presence
	}
	eq := c.MkAnd(c.MkEq(keysRef, seq), c.MkEq(ts.GetMapPresence(ref), presence), c.MkEq(ts.GetMapValues(ref), r.values))
	rebuilt := ts.WrapMap(ref)
	r.finish(rebuilt, keysRef, eq, active, pastLimit, !pruneNulls, origSeq)
	return rebuilt
}

func (r *containerRebuilder) finish(rebuilt, seqRef, eq, active, pastLimit *smt.Term, preserveLength bool, origSeq *smt.Term) {
	c, x := r.cv.c, r.cv.x
	x.addConstraint(c.MkImplies(active, MkOrFlattened(c, pastLimit, eq)))
	if preserveLength {
		x.addConstraint(c.MkImplies(MkAndFlattened(c, active, pastLimit), c.MkEq(c.MkLength(seqRef), c.MkLength(origSeq))))
	}
	x.propagateTruncatedTypeConstraint(rebuilt, r.kept)
}
