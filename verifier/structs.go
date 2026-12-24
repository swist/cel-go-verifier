package verifier

import (
	"fmt"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"
	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/swist/cel-go-verifier/smt"
)

// TypeProvider describes the struct types the verifier models.
type TypeProvider interface {
	// StructTypeNames lists the struct types, in a stable order.
	StructTypeNames() []string
	// FieldType returns the type of a field of a struct type.
	FieldType(message, field string) (FieldInfo, bool)
}

// ProtoTypes is implemented by type providers whose struct types are
// protobuf messages. Their literals and fields follow protobuf semantics:
// field presence, oneofs, numeric widths and closed enums.
type ProtoTypes interface {
	MessageDescriptor(name string) (protoreflect.MessageDescriptor, bool)
}

// FieldInfo describes a struct field.
type FieldInfo struct {
	// Type is the field's type. Protobuf enums are int types for which
	// EnumTypeName reports the enum's name.
	Type *types.Type
	// IsEnum marks singular enum fields.
	IsEnum bool
	// Proto describes the field of a protobuf message, or is nil.
	Proto protoreflect.FieldDescriptor
}

const maxUint32 = 0xFFFFFFFF

var enumTypes = map[*types.Type]string{}
var enumTypesByName = map[string]*types.Type{}

// EnumType returns the type of values of the protobuf enum name: an int type
// that EnumTypeName recognizes.
func EnumType(name string) *types.Type {
	if t, ok := enumTypesByName[name]; ok {
		return t
	}
	t := *types.IntType
	enumTypes[&t] = name
	enumTypesByName[name] = &t
	return &t
}

// EnumTypeName returns the name of the enum t is the type of, if any.
func EnumTypeName(t *types.Type) (string, bool) {
	n, ok := enumTypes[t]
	return n, ok
}

func isEnumType(t *types.Type) bool { _, ok := enumTypes[t]; return ok }

// structTranslator translates struct literals.
type structTranslator struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	tr       *astTranslator
	fv       *fieldValidator
	proto    *protoStructModel
	defModel *defaultStructModel
	defaults *defaultValues
	wkt      *wktTranslator
}

func newStructTranslators(x *translationContext, tp TypeProvider, tr *astTranslator) (*structTranslator, *selectTranslator) {
	defaults := &defaultValues{x: x, c: x.c, ts: x.ts, emptyMsg: map[string]*smt.Term{}}
	fv := newFieldValidator(x)
	proto := &protoStructModel{x: x, c: x.c, ts: x.ts, tp: tp, defaults: defaults}
	st := &structTranslator{
		x: x, c: x.c, ts: x.ts, tr: tr, fv: fv, proto: proto, defaults: defaults,
		defModel: &defaultStructModel{x: x, c: x.c, defaults: defaults, unsetBools: map[[2]string]*smt.Term{}},
	}
	st.wkt = &wktTranslator{x: x, c: x.c, ts: x.ts, st: st, fv: fv, defaults: defaults}
	sel := &selectTranslator{x: x, c: x.c, ts: x.ts, tr: tr, defaults: defaults, proto: proto, tp: tp}
	return st, sel
}

func (st *structTranslator) translateStruct(e ast.Expr, a *ast.AST) tv {
	c, ts := st.c, st.ts
	s := e.AsStruct()
	name := s.TypeName()
	if isWellKnownType(name) {
		return st.wkt.translate(e, a)
	}
	literal := st.newLiteral(name)
	msgRef := ts.MkMessageRefConst("!msg_ref")
	values := c.MkConstArray(c.StringSort(), ts.MkUnknown())
	presence := c.MkConstArray(c.StringSort(), c.MkFalse())
	var elems []tv
	var fieldValues []*smt.Term
	invalid := newOrderedTVs()
	var fieldKeys []string
	seenKey := map[string]bool{}
	lastHasValue := map[string]*smt.Term{}
	fieldOrder := map[string]*smt.Term{}
	fieldActive := map[string]*smt.Term{}
	for i, f := range s.Fields() {
		fe := f.AsStructField()
		fieldKey := fe.Name()
		key := MkZ3String(c, fieldKey)
		entry := st.translateEntry(fe, a)
		fieldType := st.declaredFieldType(name, fieldKey).Type
		validation := st.fv.validateStructEntry(fieldType, literal.fieldRules(fieldKey), fe, entry)
		// Leave unset fields at Unknown so Z3 compares structs structurally without quantifiers.
		isUnset := literal.unsetCondition(fieldKey, fieldType, validation.value, validation.isValid, entry.hasValue)
		st.recordFieldValidity(invalid, fieldKey, validation, entry)
		elems = append(elems, entry.valueTV)
		// Concrete fields enforce element types statically, so only non-concrete
		// fields can expose a truncated type constraint through struct equality.
		if !isConcrete(fieldType) {
			fieldValues = append(fieldValues, validation.value)
		}
		bypass := c.MkOr(c.MkNot(entry.hasValue), isUnset)
		repeated := seenKey[fieldKey]
		if !repeated {
			seenKey[fieldKey] = true
			fieldKeys = append(fieldKeys, fieldKey)
		}
		unsetValues, unsetPresence := values, presence
		if repeated {
			unsetValues = c.MkStore(values, key, ts.MkUnknown())
			unsetPresence = c.MkStore(presence, key, c.MkFalse())
		}
		values = c.MkITE(bypass, unsetValues, c.MkStore(values, key, validation.value))
		presence = c.MkITE(bypass, unsetPresence, c.MkStore(presence, key, c.MkTrue()))
		if prev, ok := lastHasValue[fieldKey]; ok {
			fieldOrder[fieldKey] = c.MkITE(prev, fieldOrder[fieldKey], c.MkInt(int64(i)))
		} else {
			fieldOrder[fieldKey] = c.MkInt(int64(i))
		}
		lastHasValue[fieldKey] = entry.hasValue
		fieldActive[fieldKey] = c.MkNot(bypass)
	}
	// Clear an active field when an active same-oneof field ordered later
	// overrides it (repeated keys keep their first active position).
	for _, fieldKey := range fieldKeys {
		var overriddenBy []*smt.Term
		for _, succ := range fieldKeys {
			if succ != fieldKey && literal.sharesOneof(fieldKey, succ) {
				overriddenBy = append(overriddenBy, c.MkAnd(fieldActive[succ], c.MkGt(fieldOrder[succ], fieldOrder[fieldKey])))
			}
		}
		if len(overriddenBy) == 0 {
			continue
		}
		overridden := MkOrFlattened(c, overriddenBy...)
		key := MkZ3String(c, fieldKey)
		values = c.MkITE(overridden, c.MkStore(values, key, ts.MkUnknown()), values)
		presence = c.MkITE(overridden, c.MkStore(presence, key, c.MkFalse()), presence)
	}
	baseTaint := literal.finish()
	st.x.addConstraint(c.MkEq(ts.GetMsgTypeName(msgRef), MkZ3String(c, name)))
	st.x.addConstraint(c.MkEq(ts.GetMsgValues(msgRef), values))
	st.x.addConstraint(c.MkEq(ts.GetMsgPresence(msgRef), presence))
	msgVal := ts.WrapMessage(msgRef)
	st.x.propagateTruncatedTypeConstraint(msgVal, fieldValues)
	elems = append(elems, invalid.values()...)
	return propagateStrict(ts, extractOpName(e), msgVal, e, baseTaint, elems)
}

func (st *structTranslator) newLiteral(name string) structLiteral {
	if l, ok := st.proto.newLiteral(name); ok {
		return l
	}
	return st.defModel.newLiteral(name)
}

func (st *structTranslator) declaredFieldType(message, field string) FieldInfo {
	fi, ok := st.x.typeProvider.FieldType(message, field)
	if !ok {
		panic(fmt.Errorf("field %s is not declared by struct type %s; declare the verifier with the same struct type as the compiler", field, message))
	}
	return fi
}

// structEntry is a translated struct literal entry.
type structEntry struct {
	valueTV  tv
	hasValue *smt.Term
	value    *smt.Term
}

func (st *structTranslator) translateEntry(fe ast.StructField, a *ast.AST) structEntry {
	c, ts := st.c, st.ts
	v := st.tr.translateExpr(fe.Value(), a)
	if !fe.IsOptional() {
		return structEntry{v, c.MkTrue(), v.z3}
	}
	isOpt := ts.IsOptional(v.z3)
	checked := ts.WithRuntimeError(v.z3, c.MkAnd(c.MkNot(ts.IsUnknown(v.z3)), c.MkNot(isOpt)))
	ref := ts.GetOptionalRef(checked)
	return structEntry{v.withZ3Expr(checked, fe.Value()), c.MkAnd(isOpt, ts.OptHasValue(ref)), ts.GetOptionalValue(ref)}
}

func (st *structTranslator) recordFieldValidity(invalid *orderedTVs, fieldKey string, val fieldValidation, entry structEntry) {
	c, ts := st.c, st.ts
	approx := MkOrFlattened(c, entry.valueTV.approx, MkAndFlattened(c, entry.hasValue, val.isApproximate))
	invalid.put(fieldKey, tv{
		z3:         ts.WithRuntimeError(ts.MkNull(), MkAndFlattened(c, entry.hasValue, c.MkNot(val.isValid))),
		approx:     approx,
		unverified: MkAndFlattened(c, entry.hasValue, val.mayHaveUnverifiedEntry),
	})
}

// orderedTVs is a map of translated values that iterates in first-insertion order.
type orderedTVs struct {
	keys []string
	m    map[string]tv
}

func newOrderedTVs() *orderedTVs { return &orderedTVs{m: map[string]tv{}} }

func (o *orderedTVs) put(k string, v tv) {
	if _, ok := o.m[k]; !ok {
		o.keys = append(o.keys, k)
	}
	o.m[k] = v
}

func (o *orderedTVs) values() []tv {
	out := make([]tv, len(o.keys))
	for i, k := range o.keys {
		out[i] = o.m[k]
	}
	return out
}
