package verifier

import (
	"sort"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/operators"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// selectTranslator translates field selection: e.f, has(e.f) and e.?f.
type selectTranslator struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	tr       *astTranslator
	defaults *defaultValues
	proto    *protoStructModel
	tp       TypeProvider
}

type fieldAccess struct{ presence, value *smt.Term }

func (s *selectTranslator) containerAccess(isMap bool, operand *smt.Term, field string, guard *smt.Term) fieldAccess {
	c, ts := s.c, s.ts
	var presence, value *smt.Term
	if isMap {
		ref := ts.GetMapRef(operand)
		key := ts.MkString(field)
		presence = c.MkSelect(ts.GetMapPresence(ref), key)
		value = c.MkSelect(ts.GetMapValues(ref), key)
	} else {
		ref := ts.GetMessageRef(operand)
		key := MkZ3String(c, field)
		presence = c.MkSelect(ts.GetMsgPresence(ref), key)
		value = c.MkSelect(ts.GetMsgValues(ref), key)
	}
	s.x.constrainValidValue(MkAndFlattened(c, guard, presence), value)
	return fieldAccess{presence, value}
}

func typeOrDyn(a *ast.AST, e ast.Expr) *types.Type {
	if t, ok := a.TypeMap()[e.ID()]; ok && t != nil {
		return t
	}
	return types.DynType
}

// translateSelect translates e.f, has(e.f) or e.?f (an optional of e.f if
// has(e.f), else empty).
func (s *selectTranslator) translateSelect(e ast.Expr, a *ast.AST) tv {
	c, ts := s.c, s.ts
	isOptional := e.Kind() == ast.CallKind && e.AsCall().FunctionName() == operators.OptSelect
	var operandExpr ast.Expr
	var field string
	testOnly := false
	if isOptional {
		operandExpr = e.AsCall().Args()[0]
		field = string(e.AsCall().Args()[1].AsLiteral().(types.String))
	} else {
		operandExpr = e.AsSelect().Operand()
		field = e.AsSelect().FieldName()
		testOnly = e.AsSelect().IsTestOnly()
	}
	operandTV := s.tr.translateExpr(operandExpr, a)
	operandVerified := MkNotFlattened(c, operandTV.mayHaveUnverifiedEntry(c))
	operand := operandTV.z3
	operandType := typeOrDyn(a, operandExpr)
	// Performance only: an operand of a known type other than optional isn't one.
	mayBeOptional := isOptionalType(operandType) || !isStaticallyKnown(operandType)
	isOptOperand, hasValue, shouldEvaluate := c.MkFalse(), c.MkFalse(), c.MkTrue()
	if mayBeOptional {
		ref := ts.GetOptionalRef(operand)
		isOptOperand = ts.IsOptional(operand)
		hasValue = ts.OptHasValue(ref)
		shouldEvaluate = c.MkITE(isOptOperand, hasValue, c.MkTrue())
		operand = c.MkITE(isOptOperand, ts.GetOptionalValue(ref), operand)
	}
	var presenceResult, valueResult *smt.Term
	approximation, presenceError := c.MkFalse(), c.MkFalse()
	switch {
	case operandType.Kind() == types.MapKind:
		acc := s.containerAccess(true, operand, field, shouldEvaluate)
		presenceResult = acc.presence
		valueResult = c.MkITE(acc.presence, acc.value, ts.MkError())
	case operandType.Kind() == types.StructKind:
		acc := s.containerAccess(false, operand, field, shouldEvaluate)
		presenceResult = acc.presence
		isMsg := ts.IsMessage(operand)
		if !testOnly && operandExpr.Kind() != ast.StructKind {
			guard := MkAndFlattened(c, isMsg, acc.presence, operandVerified)
			approximation = s.proto.constrainSelectedField(operandType.TypeName(), field, acc.value, guard)
		}
		if operandTV.mayHaveUnverifiedEntry(c).IsFalse() {
			if testOnly || isOptional {
				valueResult = acc.value
			} else {
				valueResult = c.MkITE(acc.presence, acc.value, s.defaults.get(typeOrDyn(a, e)))
			}
		} else {
			read := s.dynamicMessageRead(operand, acc, field, testOnly, false, shouldEvaluate, isMsg, operandVerified)
			presenceError = c.MkOr(c.MkNot(isMsg), read.isUndeclared)
			approximation = MkOrFlattened(c, approximation, read.approximation)
			valueResult = c.MkITE(isMsg, read.value, ts.MkError())
		}
	default:
		isMap, isMsg := ts.IsMap(operand), ts.IsMessage(operand)
		mapAcc := s.containerAccess(true, operand, field, c.MkAnd(shouldEvaluate, isMap))
		msgAcc := s.containerAccess(false, operand, field, c.MkAnd(shouldEvaluate, isMsg))
		presenceResult = NewSwitch(c).Case(isMsg, msgAcc.presence).Case(isMap, mapAcc.presence).Build(c.MkFalse())
		read := s.dynamicMessageRead(operand, msgAcc, field, testOnly, true, shouldEvaluate, isMsg, operandVerified)
		approximation = read.approximation
		mapRead := c.MkITE(mapAcc.presence, mapAcc.value, ts.MkError())
		// Testing an undeclared field, or a field of something other than a map or message, errors.
		presenceError = c.MkOr(read.isUndeclared, c.MkNot(c.MkOr(isMap, isMsg)))
		valueResult = NewSwitch(c).Case(isMsg, read.value).Case(isMap, mapRead).Build(ts.MkError())
	}
	access := valueResult
	if testOnly {
		access = ts.WithRuntimeError(ts.WrapBool(presenceResult), presenceError)
	}
	chained := access
	if !testOnly && (isOptional || mayBeOptional) {
		chained = c.MkITE(presenceError, ts.MkError(),
			c.MkITE(presenceResult, s.x.mkOptionalOf(valueResult), ts.MkOptionalNone()))
		if isOptional {
			access = chained
		} else {
			access = valueResult
		}
	}
	if mayBeOptional {
		empty := ts.MkOptionalNone()
		if testOnly {
			empty = ts.MkBool(false)
		}
		access = c.MkITE(isOptOperand, c.MkITE(hasValue, chained, empty), access)
	}
	s.x.addConstraint(MkOrFlattened(c, operandTV.mayHaveUnverifiedEntry(c), s.x.tcg.createTypeConstraint(access, e, a)))
	res := propagateStrictExpr(ts, access, e, []tv{operandTV})
	// Map presence is only linked to the keys up to the unroll limit.
	if operandType.Kind() == types.StructKind {
		return res.withApproximation(c, approximation)
	}
	return res.withApproximation(c, MkOrFlattened(c, c.MkAnd(shouldEvaluate, s.x.isTruncatedMap(operand)), approximation))
}

type dynamicMessageRead struct{ value, isUndeclared, approximation *smt.Term }

func (s *selectTranslator) structTypeNames() []string {
	var names []string
	for _, n := range s.tp.StructTypeNames() {
		if !isWellKnownType(n) {
			names = append(names, n)
		}
	}
	sort.Strings(names)
	return names
}

func (s *selectTranslator) dynamicMessageRead(operand *smt.Term, msgAcc fieldAccess, field string, testOnly, constrainFieldTypes bool, shouldEvaluate, isMsg, operandVerified *smt.Term) dynamicMessageRead {
	c, ts := s.c, s.ts
	// Well-known types are never messages at runtime.
	typeName := ts.GetMsgTypeName(ts.GetMessageRef(operand))
	read := NewSwitch(c)
	var modeled, undeclared, taints []*smt.Term
	for _, name := range s.structTypeNames() {
		isType := c.MkEq(typeName, MkZ3String(c, name))
		modeled = append(modeled, isType)
		fi, ok := s.tp.FieldType(name, field)
		if !ok {
			undeclared = append(undeclared, isType)
			read.Case(isType, ts.MkError())
			continue
		}
		if testOnly {
			continue
		}
		if constrainFieldTypes {
			guard := MkAndFlattened(c, shouldEvaluate, isMsg, isType, msgAcc.presence, operandVerified)
			s.x.addConstraint(c.MkImplies(guard, s.x.tcg.forTypeGuarded(msgAcc.value, fi.Type, guard)))
			taints = append(taints, s.proto.constrainSelectedField(name, field, msgAcc.value, guard))
		}
		read.Case(isType, c.MkITE(msgAcc.presence, msgAcc.value, s.defaults.get(fi.Type)))
	}
	isUnmodeled := c.MkAnd(shouldEvaluate, isMsg, c.MkNot(MkOrFlattened(c, modeled...)))
	// Messages of other types aren't modeled.
	unmodeled := s.x.recordApproximation("messages of types the type provider doesn't declare", isUnmodeled)
	pair := []*smt.Sort{c.StringSort(), c.StringSort()}
	fieldExpr := MkZ3String(c, field)
	isUnmodeledUndeclared := c.MkAnd(isUnmodeled,
		c.MkApp(ts.InternFuncDecl("!undeclared_field", pair, c.BoolSort()), typeName, fieldExpr))
	undeclared = append(undeclared, isUnmodeledUndeclared)
	unmodeledDefault := c.MkApp(ts.InternFuncDecl("!unmodeled_field_default", pair, ts.celValueSort), typeName, fieldExpr)
	s.x.constrainValidValue(c.MkAnd(isUnmodeled, c.MkNot(isUnmodeledUndeclared), c.MkNot(msgAcc.presence)), unmodeledDefault)
	read.Case(isUnmodeledUndeclared, ts.MkError())
	return dynamicMessageRead{
		value:         read.Build(c.MkITE(msgAcc.presence, msgAcc.value, unmodeledDefault)),
		isUndeclared:  c.MkAnd(isMsg, MkOrFlattened(c, undeclared...)),
		approximation: MkOrFlattened(c, unmodeled, MkOrFlattened(c, taints...)),
	}
}
