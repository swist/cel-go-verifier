package verifier

import (
	"fmt"

	"cel.dev/cel-go/common/types"
	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/swist/cel-go-verifier/smt"
)

// defaultValues builds the value a field of a given type reads as when unset.
type defaultValues struct {
	x         *translationContext
	c         *smt.Context
	ts        *TypeSystem
	emptyMsg  map[string]*smt.Term
	emptyList *smt.Term
	emptyMap  *smt.Term
}

// get is the value of an unset field of type t.
// TODO: proto2 fields with a custom default read as their type's zero value.
func (d *defaultValues) get(t *types.Type) *smt.Term {
	c, ts := d.c, d.ts
	if isNullable(t) {
		return ts.MkNull()
	}
	if isOptionalType(t) {
		return ts.MkOptionalNone()
	}
	switch t.Kind() {
	case types.IntKind:
		return ts.MkInt(0)
	case types.BoolKind:
		return ts.MkBool(false)
	case types.StringKind:
		return ts.MkString("")
	case types.BytesKind:
		return ts.MkBytes("")
	case types.DoubleKind:
		return ts.MkDouble(0.0)
	case types.UintKind:
		return ts.MkUint64(0)
	case types.TimestampKind:
		return ts.WrapTimestamp(c.MkInt(0))
	case types.DurationKind:
		return ts.WrapDuration(c.MkInt(0))
	case types.DynKind:
		return ts.MkNull()
	case types.AnyKind:
		return ts.MkError()
	case types.ListKind:
		if d.emptyList == nil {
			d.emptyList = ts.MkListRefConst("!empty_list")
			d.x.addConstraint(c.MkEq(ts.GetSeq(d.emptyList), c.MkEmptySeq(c.SeqSort(ts.celValueSort))))
		}
		return ts.WrapList(d.emptyList)
	case types.MapKind:
		if d.emptyMap == nil {
			d.emptyMap = ts.MkMapRefConst("!empty_map")
			d.x.addConstraint(c.MkEq(ts.GetMapPresence(d.emptyMap), c.MkConstArray(ts.celValueSort, c.MkFalse())))
			d.x.addConstraint(c.MkEq(ts.GetMapValues(d.emptyMap), c.MkConstArray(ts.celValueSort, ts.MkUnknown())))
			d.x.addConstraint(c.MkEq(ts.GetMapKeys(d.emptyMap), c.MkEmptySeq(c.SeqSort(ts.celValueSort))))
		}
		return ts.WrapMap(d.emptyMap)
	case types.StructKind:
		name := t.TypeName()
		ref, ok := d.emptyMsg[name]
		if !ok {
			ref = ts.MkMessageRefConst("!empty_msg_ref_" + name)
			d.x.addConstraint(c.MkEq(ts.GetMsgPresence(ref), c.MkConstArray(c.StringSort(), c.MkFalse())))
			d.x.addConstraint(c.MkEq(ts.GetMsgValues(ref), c.MkConstArray(c.StringSort(), ts.MkUnknown())))
			d.x.addConstraint(c.MkEq(ts.GetMsgTypeName(ref), MkZ3String(c, name)))
			d.emptyMsg[name] = ref
		}
		return ts.WrapMessage(ref)
	}
	return ts.MkUnknown()
}

// zeroOrEmptyMatch returns when val (valid per isValid) is zero or empty.
func (d *defaultValues) zeroOrEmptyMatch(fieldType *types.Type, val, isValid *smt.Term) (*smt.Term, bool) {
	c, ts := d.c, d.ts
	switch k := fieldType.Kind(); {
	case isPrimitiveKind(k):
		return c.MkEq(val, d.get(fieldType)), true
	case k == types.ListKind || k == types.MapKind:
		var elements *smt.Term
		if k == types.ListKind {
			elements = ts.GetSeq(ts.GetListRef(val))
		} else {
			elements = ts.GetMapKeys(ts.GetMapRef(val))
		}
		return c.MkAnd(isValid, c.MkEq(c.MkLength(elements), c.MkInt(0))), true
	}
	return nil, false
}

// structLiteral holds the field-level presence and oneof rules of one struct literal.
type structLiteral interface {
	// unsetCondition returns when this entry leaves fieldKey unset.
	unsetCondition(fieldKey string, fieldType *types.Type, value, isValid, hasValue *smt.Term) *smt.Term
	// fieldRules returns the validation and null-handling rules applied when writing fieldKey.
	fieldRules(fieldKey string) fieldRules
	// sharesOneof returns whether two fields belong to the same oneof.
	sharesOneof(fieldKey, otherFieldKey string) bool
	// finish finalizes the literal after all entries and returns any approximation condition.
	finish() *smt.Term
}

// fieldRules are the null-handling and container entry validation rules for
// a field, map key or element.
type fieldRules interface {
	acceptsNullAsUnset(fieldType *types.Type) bool
	approximatesNullField(fieldType *types.Type) bool
	// prunesNullElements reports whether protobuf null-pruning applies to repeated and map entries.
	prunesNullElements() bool
	// convertsToJSON reports whether dyn and any entries follow protobuf JSON conversion rules.
	convertsToJSON() bool
	mapKey() fieldRules
	mapValue() fieldRules
	listElement() fieldRules
	// hasScalarRule reports whether the field applies a width, float narrowing, or closed-enum rule.
	hasScalarRule() bool
	// applyScalarRule applies any such rule when writing val.
	applyScalarRule(val, guard *smt.Term) (fieldValidation, bool)
	// unverifiedContainerEntry is the condition under which a rejected container
	// entry may succeed at runtime.
	unverifiedContainerEntry(val *smt.Term) (*smt.Term, bool)
}

// baseRules are rules without null handling or scalar rules.
type baseRules struct{ json, approxNull bool }

var (
	noRules          fieldRules = baseRules{}
	jsonRules        fieldRules = baseRules{json: true}
	defaultNullRules fieldRules = baseRules{approxNull: true}
)

func (r baseRules) acceptsNullAsUnset(*types.Type) bool { return false }
func (r baseRules) approximatesNullField(t *types.Type) bool {
	return r.approxNull && isNullUnsetField(t)
}
func (r baseRules) prunesNullElements() bool { return false }
func (r baseRules) convertsToJSON() bool     { return r.json }
func (r baseRules) mapKey() fieldRules       { return noRules }
func (r baseRules) mapValue() fieldRules {
	if r.json {
		return jsonRules
	}
	return noRules
}
func (r baseRules) listElement() fieldRules { return r.mapValue() }
func (r baseRules) hasScalarRule() bool     { return false }
func (r baseRules) applyScalarRule(*smt.Term, *smt.Term) (fieldValidation, bool) {
	return fieldValidation{}, false
}
func (r baseRules) unverifiedContainerEntry(*smt.Term) (*smt.Term, bool) { return nil, false }

const unmodeledPresenceReason = "field presence of struct types"

// defaultStructModel is the semantics of struct types not handled by a more
// specific model: fields are independent (no oneofs), and absent fields read
// as unset.
type defaultStructModel struct {
	x          *translationContext
	c          *smt.Context
	defaults   *defaultValues
	unsetBools map[[2]string]*smt.Term
}

func (m *defaultStructModel) newLiteral(name string) structLiteral {
	return &defaultLiteral{m: m, name: name}
}

type defaultLiteral struct {
	m                 *defaultStructModel
	name              string
	unmodeledPresence []*smt.Term
}

func (l *defaultLiteral) unsetCondition(fieldKey string, fieldType *types.Type, value, isValid, hasValue *smt.Term) *smt.Term {
	c := l.m.c
	zeroOrEmpty, ok := l.m.defaults.zeroOrEmptyMatch(fieldType, value, isValid)
	mayBeUnset := c.MkTrue()
	if ok {
		mayBeUnset = zeroOrEmpty
	}
	l.unmodeledPresence = append(l.unmodeledPresence, MkAndFlattened(c, hasValue, mayBeUnset))
	// Only a unique zero/empty form identifies a value across literals; fields
	// without one get a fresh symbol per entry so distinct values don't alias.
	var unsetBool *smt.Term
	if ok {
		k := [2]string{l.name, fieldKey}
		if unsetBool = l.m.unsetBools[k]; unsetBool == nil {
			unsetBool = c.MkFreshConst("!unset", c.BoolSort())
			l.m.unsetBools[k] = unsetBool
		}
	} else {
		unsetBool = c.MkFreshConst("!unset", c.BoolSort())
	}
	return MkAndFlattened(c, mayBeUnset, unsetBool)
}

func (l *defaultLiteral) sharesOneof(string, string) bool { return false }
func (l *defaultLiteral) fieldRules(string) fieldRules    { return defaultNullRules }
func (l *defaultLiteral) finish() *smt.Term {
	return l.m.x.recordApproximation(unmodeledPresenceReason, MkOrFlattened(l.m.c, l.unmodeledPresence...))
}

func isNullUnsetField(t *types.Type) bool {
	k := t.Kind()
	return isNullable(t) || k == types.StructKind || k == types.TimestampKind || k == types.DurationKind
}

// protoStructModel is the semantics of protobuf messages: field presence,
// oneofs, numeric widths, and closed enums.
type protoStructModel struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	tp       TypeProvider
	defaults *defaultValues
}

type protoFieldRule int

const (
	ruleNone protoFieldRule = iota
	ruleInt32
	ruleUint32
	ruleFloat
	ruleClosedEnum
)

const unknownClosedEnumReason = "unknown values for closed protobuf enum fields"

func (m *protoStructModel) descriptor(name string) (protoreflect.MessageDescriptor, bool) {
	p, ok := m.tp.(ProtoTypes)
	if !ok {
		return nil, false
	}
	return p.MessageDescriptor(name)
}

func (m *protoStructModel) newLiteral(name string) (structLiteral, bool) {
	md, ok := m.descriptor(name)
	if !ok {
		return nil, false
	}
	return &protoLiteral{m: m, md: md}, true
}

func (m *protoStructModel) fieldDescriptor(md protoreflect.MessageDescriptor, fieldKey string) protoreflect.FieldDescriptor {
	if fd := findFieldDescriptor(md, fieldKey); fd != nil {
		return fd
	}
	panic(fmt.Errorf("missing descriptor for field %s.%s", md.FullName(), fieldKey))
}

// constrainSelectedField constrains a selected field value of a protobuf
// message when guard holds, returning any approximation condition
// introduced by closed-enum rules.
func (m *protoStructModel) constrainSelectedField(structName, fieldKey string, val, guard *smt.Term) *smt.Term {
	c, ts := m.c, m.ts
	md, ok := m.descriptor(structName)
	if !ok {
		return c.MkFalse()
	}
	fd := m.fieldDescriptor(md, fieldKey)
	if fd.IsMap() {
		keyFd, valFd := fd.MapKey(), fd.MapValue()
		constrainKey, constrainVal := hasSelectedRule(keyFd), hasSelectedRule(valFd)
		if !constrainKey && !constrainVal {
			return c.MkFalse()
		}
		ref := ts.GetMapRef(val)
		values := ts.GetMapValues(ref)
		return m.constrainSelectedElements(guard, val, ts.GetMapKeys(ref), func(g, k *smt.Term) *smt.Term {
			kt, vt := c.MkFalse(), c.MkFalse()
			if constrainKey {
				kt = m.constrainSelectedScalar(keyFd, k, g)
			}
			if constrainVal {
				vt = m.constrainSelectedScalar(valFd, c.MkSelect(values, k), g)
			}
			return MkOrFlattened(c, kt, vt)
		})
	}
	if fd.IsList() {
		if !hasSelectedRule(fd) {
			return c.MkFalse()
		}
		return m.constrainSelectedElements(guard, val, ts.GetSeq(ts.GetListRef(val)), func(g, e *smt.Term) *smt.Term {
			return m.constrainSelectedScalar(fd, e, g)
		})
	}
	return m.constrainSelectedScalar(fd, val, guard)
}

func (m *protoStructModel) constrainSelectedElements(guard, container, seq *smt.Term, elem func(g, e *smt.Term) *smt.Term) *smt.Term {
	c := m.c
	length := c.MkLength(seq)
	limit := m.x.unrollLimit
	var taints []*smt.Term
	for i := 0; i < limit; i++ {
		idx := c.MkInt(int64(i))
		g := MkAndFlattened(c, guard, c.MkLt(idx, length))
		taints = append(taints, elem(g, c.MkNth(seq, idx)))
	}
	m.x.recordTruncatedFieldRule(MkAndFlattened(c, guard, c.MkGt(length, c.MkInt(int64(limit)))), container)
	return MkOrFlattened(c, taints...)
}

func (m *protoStructModel) constrainSelectedScalar(fd protoreflect.FieldDescriptor, val, guard *smt.Term) *smt.Term {
	c, ts := m.c, m.ts
	if isWrapperField(fd) {
		m.x.addConstraint(c.MkImplies(guard, c.MkNot(ts.IsNull(val))))
	}
	switch descriptorRule(fd) {
	case ruleInt32:
		m.x.addConstraint(c.MkImplies(guard, ts.inInt32Range(val)))
	case ruleUint32:
		m.x.addConstraint(c.MkImplies(guard, ts.inUint32Range(val)))
	case ruleFloat:
		m.x.addConstraint(c.MkImplies(guard, c.MkEq(val, ts.narrowToFloatIfDouble(guard, val))))
	case ruleClosedEnum:
		r := m.applyClosedEnum(fd, val, guard, false)
		m.x.addConstraint(c.MkImplies(guard, r.isValid))
		return r.isApproximate
	}
	return c.MkFalse()
}

type protoLiteral struct {
	m      *protoStructModel
	md     protoreflect.MessageDescriptor
	fields map[string]protoreflect.FieldDescriptor
}

func (l *protoLiteral) fd(fieldKey string) protoreflect.FieldDescriptor {
	if l.fields == nil {
		l.fields = map[string]protoreflect.FieldDescriptor{}
	}
	fd, ok := l.fields[fieldKey]
	if !ok {
		fd = l.m.fieldDescriptor(l.md, fieldKey)
		l.fields[fieldKey] = fd
	}
	return fd
}

func (l *protoLiteral) fieldRules(fieldKey string) fieldRules {
	return protoFieldRules{m: l.m, fd: l.fd(fieldKey)}
}

func (l *protoLiteral) unsetCondition(fieldKey string, fieldType *types.Type, value, isValid, hasValue *smt.Term) *smt.Term {
	c := l.m.c
	if isNullUnsetField(fieldType) {
		return c.MkEq(value, l.m.ts.MkNull())
	}
	if l.fd(fieldKey).HasPresence() {
		return c.MkFalse()
	}
	if z, ok := l.m.defaults.zeroOrEmptyMatch(fieldType, value, isValid); ok {
		return z
	}
	return c.MkFalse()
}

func (l *protoLiteral) realOneof(fieldKey string) protoreflect.OneofDescriptor {
	od := l.fd(fieldKey).ContainingOneof()
	if od == nil || od.IsSynthetic() {
		return nil
	}
	return od
}

func (l *protoLiteral) sharesOneof(fieldKey, other string) bool {
	od := l.realOneof(fieldKey)
	return od != nil && od == l.realOneof(other)
}

func (l *protoLiteral) finish() *smt.Term { return l.m.c.MkFalse() }

type protoFieldRules struct {
	m  *protoStructModel
	fd protoreflect.FieldDescriptor
}

func (r protoFieldRules) acceptsNullAsUnset(t *types.Type) bool  { return isNullUnsetField(t) }
func (r protoFieldRules) approximatesNullField(*types.Type) bool { return false }
func (r protoFieldRules) prunesNullElements() bool               { return true }
func (r protoFieldRules) convertsToJSON() bool                   { return true }
func (r protoFieldRules) mapKey() fieldRules {
	if r.fd.IsMap() {
		return protoFieldRules{r.m, r.fd.MapKey()}
	}
	return jsonRules
}
func (r protoFieldRules) mapValue() fieldRules {
	if r.fd.IsMap() {
		return protoFieldRules{r.m, r.fd.MapValue()}
	}
	return jsonRules
}
func (r protoFieldRules) listElement() fieldRules {
	if r.fd.Cardinality() == protoreflect.Repeated {
		return r
	}
	return jsonRules
}
func (r protoFieldRules) hasScalarRule() bool { return descriptorRule(r.fd) != ruleNone }

func (r protoFieldRules) applyScalarRule(val, guard *smt.Term) (fieldValidation, bool) {
	c, ts := r.m.c, r.m.ts
	switch descriptorRule(r.fd) {
	case ruleInt32:
		return exactValidation(c, val, ts.inInt32Range(val)), true
	case ruleUint32:
		return exactValidation(c, val, ts.inUint32Range(val)), true
	case ruleFloat:
		return exactValidation(c, ts.narrowToFloatIfDouble(guard, val), c.MkTrue()), true
	case ruleClosedEnum:
		return r.m.applyClosedEnum(r.fd, val, guard, true), true
	}
	return fieldValidation{}, false
}

func (r protoFieldRules) unverifiedContainerEntry(val *smt.Term) (*smt.Term, bool) {
	c, ts := r.m.c, r.m.ts
	fd := r.fd
	if fd.Kind() == protoreflect.MessageKind || fd.Kind() == protoreflect.GroupKind {
		if isWellKnownType(string(fd.Message().FullName())) {
			return nil, false
		}
		return ts.IsMessage(val), true
	}
	if parent, ok := fd.Parent().(protoreflect.MessageDescriptor); !ok || !parent.IsMapEntry() {
		return nil, false
	}
	switch fd.Kind() {
	case protoreflect.StringKind, protoreflect.BoolKind:
		return c.MkTrue(), true
	case protoreflect.Int64Kind, protoreflect.Sint64Kind, protoreflect.Sfixed64Kind, protoreflect.DoubleKind:
		// The runtime's map entry conversion rejects only numbers of the wrong kind.
		return c.MkNot(MkOrFlattened(c, ts.IsInt(val), ts.IsUint(val), ts.IsDouble(val))), true
	}
	return nil, false
}

func (m *protoStructModel) applyClosedEnum(fd protoreflect.FieldDescriptor, val, guard *smt.Term, normalize bool) fieldValidation {
	c, ts := m.c, m.ts
	inInt32 := ts.inInt32Range(val)
	validInt := c.MkAnd(ts.IsInt(val), inInt32)
	var known []*smt.Term
	iv := ts.GetInt(val)
	vals := fd.Enum().Values()
	for i := 0; i < vals.Len(); i++ {
		known = append(known, c.MkEq(iv, c.MkInt(int64(vals.Get(i).Number()))))
	}
	unknownEnum := c.MkNot(MkOrFlattened(c, known...))
	var defaultNumber int64
	// A field without an explicit default defaults to the enum's first value.
	if dv := fd.DefaultEnumValue(); dv != nil && fd.Cardinality() != protoreflect.Repeated {
		defaultNumber = int64(dv.Number())
	} else {
		defaultNumber = int64(vals.Get(0).Number())
	}
	closedValid := c.MkBoolConst("!closed_enum_valid:" + string(fd.FullName()))
	stripToDefault := c.MkBoolConst("!closed_enum_default:" + string(fd.FullName()))
	allowUnknown := closedValid
	result := val
	if normalize {
		result = c.MkITE(MkAndFlattened(c, validInt, unknownEnum, stripToDefault), ts.MkInt(defaultNumber), val)
	} else {
		allowUnknown = c.MkAnd(closedValid, c.MkNot(stripToDefault))
	}
	return fieldValidation{
		value:   result,
		isValid: c.MkAnd(inInt32, c.MkImplies(c.MkAnd(validInt, unknownEnum), allowUnknown)),
		isApproximate: m.x.recordApproximation(unknownClosedEnumReason,
			MkAndFlattened(c, guard, validInt, unknownEnum)),
		mayHaveUnverifiedEntry: c.MkFalse(),
	}
}

func hasSelectedRule(fd protoreflect.FieldDescriptor) bool {
	return descriptorRule(fd) != ruleNone || isWrapperField(fd)
}

func isWrapperField(fd protoreflect.FieldDescriptor) bool {
	return fd.Kind() == protoreflect.MessageKind && isWrapperType(string(fd.Message().FullName()))
}

func descriptorRule(fd protoreflect.FieldDescriptor) protoFieldRule {
	switch fd.Kind() {
	case protoreflect.Int32Kind, protoreflect.Sint32Kind, protoreflect.Sfixed32Kind:
		return ruleInt32
	case protoreflect.Uint32Kind, protoreflect.Fixed32Kind:
		return ruleUint32
	case protoreflect.FloatKind:
		return ruleFloat
	case protoreflect.EnumKind:
		// Like Java's legacyEnumFieldTreatedAsClosed, proto2 fields of open enums are closed.
		if fd.Enum().IsClosed() || fd.ParentFile().Syntax() == protoreflect.Proto2 {
			return ruleClosedEnum
		}
		return ruleInt32
	case protoreflect.MessageKind:
		switch fd.Message().FullName() {
		case int32Wrapper:
			return ruleInt32
		case uint32Wrapper:
			return ruleUint32
		case floatWrapper:
			return ruleFloat
		}
	}
	return ruleNone
}
