package verifier

import (
	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// wktTranslator translates literals of well-known protobuf types.
type wktTranslator struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	st       *structTranslator
	fv       *fieldValidator
	defaults *defaultValues
}

func (w *wktTranslator) translate(e ast.Expr, a *ast.AST) tv {
	c, ts := w.c, w.ts
	name := e.AsStruct().TypeName()
	switch {
	case isJSONWkt(name):
		return w.translateJSON(e, a)
	case isWrapperType(name):
		return w.translateWrapper(e, a)
	case name == timestampMessage:
		return w.translateTime(e, a, 0, func(seconds, nanos, total *smt.Term) *smt.Term {
			return ts.WithRuntimeError(ts.WrapTimestamp(total), ts.CheckTimestampOverflow(total))
		})
	case name == durationMessage:
		return w.translateTime(e, a, -maxNanos, func(seconds, nanos, total *smt.Term) *smt.Term {
			signMismatch := c.MkOr(
				c.MkAnd(c.MkGt(seconds, c.MkInt(0)), c.MkLt(nanos, c.MkInt(0))),
				c.MkAnd(c.MkLt(seconds, c.MkInt(0)), c.MkGt(nanos, c.MkInt(0))))
			return ts.WithRuntimeError(ts.WrapDuration(total), signMismatch, ts.CheckDurationOverflow(total))
		})
	case name == anyMessage:
		return w.translateAny(e, a)
	}
	panic("verifier: unexpected well-known type " + name)
}

// wellKnownCELType is the CEL type values of a well-known type have.
func wellKnownCELType(name string) *types.Type {
	switch name {
	case valueMessage:
		return types.DynType
	case listValueMessage:
		return dynListType
	case structMessage:
		return stringDynMapType
	case anyMessage:
		return types.AnyType
	case timestampMessage:
		return types.TimestampType
	case durationMessage:
		return types.DurationType
	}
	if t, ok := wrapperTargets[name]; ok {
		return types.NewNullableType(t)
	}
	return types.DynType
}

// translateJSON maps JSON well-known types to native values directly.
func (w *wktTranslator) translateJSON(e ast.Expr, a *ast.AST) tv {
	c, ts := w.c, w.ts
	s := e.AsStruct()
	fallback := w.defaults.get(wellKnownCELType(s.TypeName()))
	var elems []tv
	type access struct{ presence, value *smt.Term }
	fields := map[string]access{}
	fieldOrder := map[string]*smt.Term{}
	invalid := newOrderedTVs()
	for i, f := range s.Fields() {
		fe := f.AsStructField()
		entry := w.st.translateEntry(fe, a)
		elems = append(elems, entry.valueTV)
		key := fe.Name()
		fi := w.st.declaredFieldType(s.TypeName(), key)
		v := w.fv.validateStructEntry(fi.Type, jsonRules, fe, entry)
		w.st.recordFieldValidity(invalid, key, v, entry)
		unwrapped := v.value
		if fi.IsEnum || isEnumType(fi.Type) {
			unwrapped = ts.MkNull()
		}
		prev, had := fields[key]
		fields[key] = access{entry.hasValue, unwrapped}
		if had {
			fieldOrder[key] = c.MkITE(prev.presence, fieldOrder[key], c.MkInt(int64(i)))
		} else {
			fieldOrder[key] = c.MkInt(int64(i))
		}
	}
	elems = append(elems, invalid.values()...)
	result := fallback
	for i, f := range s.Fields() {
		key := f.AsStructField().Name()
		fa := fields[key]
		result = c.MkITE(c.MkAnd(fa.presence, c.MkEq(fieldOrder[key], c.MkInt(int64(i)))), fa.value, result)
	}
	return propagateStrictExpr(ts, result, e, elems)
}

func (w *wktTranslator) translateWrapper(e ast.Expr, a *ast.AST) tv {
	c, ts := w.c, w.ts
	name := e.AsStruct().TypeName()
	target := wrapperTargets[name]
	var elems []tv
	cur := w.resolveField(e.AsStruct(), w.defaults.get(target), a, &elems, "value")
	valid := w.x.tcg.forType(cur, target)
	switch name {
	case int32Wrapper:
		valid = c.MkAnd(valid, ts.inInt32Range(cur))
	case uint32Wrapper:
		valid = c.MkAnd(valid, ts.inUint32Range(cur))
	case floatWrapper:
		cur = ts.WrapDouble(ts.narrowToFloat(valid, ts.GetDouble(cur)))
	}
	cur = ts.WithRuntimeError(cur, c.MkNot(valid))
	return propagateStrictExpr(ts, cur, e, elems)
}

func (w *wktTranslator) translateTime(e ast.Expr, a *ast.AST, minNanos int64, factory func(seconds, nanos, total *smt.Term) *smt.Term) tv {
	c, ts := w.c, w.ts
	s := e.AsStruct()
	var elems []tv
	secondsVal := w.resolveField(s, ts.MkInt(0), a, &elems, "seconds")
	nanosVal := w.resolveField(s, ts.MkInt(0), a, &elems, "nanos")
	seconds, nanos := ts.GetInt(secondsVal), ts.GetInt(nanosVal)
	total := c.MkAdd(c.MkMul(seconds, c.MkInt(NanosPerSecond)), nanos)
	typeError := c.MkOr(c.MkNot(ts.IsInt(secondsVal)), c.MkNot(ts.IsInt(nanosVal)))
	nanosOutOfRange := c.MkOr(c.MkLt(nanos, c.MkInt(minNanos)), c.MkGe(nanos, c.MkInt(NanosPerSecond)))
	res := ts.WithRuntimeError(factory(seconds, nanos, total), typeError, nanosOutOfRange)
	return propagateStrictExpr(ts, res, e, elems)
}

func (w *wktTranslator) translateAny(e ast.Expr, a *ast.AST) tv {
	c, ts := w.c, w.ts
	s := e.AsStruct()
	var elems []tv
	typeURL := w.resolveField(s, ts.MkString(""), a, &elems, "type_url", "typeUrl")
	value := w.resolveField(s, ts.MkBytes(""), a, &elems, "value")
	str := ts.GetString(typeURL)
	slash := c.MkString("/")
	shouldUnpack := c.MkAnd(ts.IsString(typeURL), ts.IsBytes(value), c.MkContains(str, slash), c.MkNot(c.MkSuffixOf(slash, str)))
	unpacked := c.MkFreshConst("!any_unpack", ts.celValueSort)
	w.x.addConstraint(c.MkAnd(w.x.tcg.forType(unpacked, types.AnyType), c.MkNot(ts.IsUnknown(unpacked))))
	result := c.MkITE(shouldUnpack, unpacked, ts.MkError())
	baseTaint := w.x.recordApproximation("unpacking google.protobuf.Any literals", shouldUnpack)
	return propagateStrict(ts, extractOpName(e), result, e, baseTaint, elems)
}

func (w *wktTranslator) resolveField(s ast.StructExpr, def *smt.Term, a *ast.AST, elems *[]tv, names ...string) *smt.Term {
	cur := def
	for _, f := range s.Fields() {
		fe := f.AsStructField()
		match := false
		for _, n := range names {
			match = match || fe.Name() == n
		}
		if !match {
			continue
		}
		entry := w.st.translateEntry(fe, a)
		*elems = append(*elems, entry.valueTV)
		cur = w.c.MkITE(entry.hasValue, entry.value, def)
	}
	return cur
}
