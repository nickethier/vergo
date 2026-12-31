package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

type foldKind uint8

const (
	codeVal    foldKind = iota // Go code without an effect or a panic
	nilVal                     // nil of any type
	pointerVal                 // to a variable or a struct that the rule made
	functionVal
	boxVal // an interface that holds inner
	structVal
	contextVal
	typeVal // what reflect.TypeOf returns
	listVal // a slice whose elements are not code
	lostVal // not known, because two ways met
)

// foldValue is what a variable holds or an expression gives.
type foldValue struct {
	kind  foldKind
	t     types.Type
	code  foldCode
	truth constant.Value // for code: a known constant

	cell   *foldCell    // of a pointer
	fn     *types.Func  // of a function
	targs  []types.Type // and its type arguments
	lit    *foldClosure // or its literal
	recv   *foldValue   // and its receiver
	inner  *foldValue   // in an interface
	elems  []*foldValue // of a list or a struct
	parent *foldValue   // of a context, or nil for context.Background()
	key    *foldValue
	value  *foldValue
	shows  types.Type // of a typeVal
	ways   []string   // for a lost value

	from []foldRead // the variables that the code reads, see check
	heap int        // It was read from a slice, a map or an unknown struct at this time, or 0.
}

// foldRead is a read of a variable at a time. If the variable changes later, the
// code would give another value.
type foldRead struct {
	name string
	at   int
}

func plainValue(t types.Type, code foldCode) *foldValue { return &foldValue{t: t, code: code} }

// written reports whether a variable of the result holds v.
func (v *foldValue) written() bool {
	switch v.kind {
	case codeVal, nilVal:
		return true
	case boxVal:
		return v.inner.written()
	case structVal:
		return !slices.ContainsFunc(v.elems, func(e *foldValue) bool { return e != nil && !e.written() })
	}
	return false
}

func same(a, b *foldValue) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.kind != b.kind || !types.Identical(a.t, b.t) {
		return false
	}
	switch a.kind {
	case codeVal:
		if (a.truth == nil) != (b.truth == nil) || a.truth != nil && !constant.Compare(a.truth, token.EQL, b.truth) {
			return false
		}
		return slices.EqualFunc(a.code, b.code, func(x, y foldBit) bool { return x.s == y.s && x.v == y.v && x.nodes == nil && y.nodes == nil })
	case nilVal:
		return true
	case pointerVal:
		return a.cell == b.cell
	case functionVal:
		return a.fn == b.fn && slices.EqualFunc(a.targs, b.targs, types.Identical) && a.lit == b.lit && same(a.recv, b.recv)
	case boxVal:
		return same(a.inner, b.inner)
	case structVal, listVal:
		return slices.EqualFunc(a.elems, b.elems, same)
	case typeVal:
		return types.Identical(a.shows, b.shows)
	case contextVal:
		return same(a.parent, b.parent) && same(a.key, b.key) && same(a.value, b.value)
	}
	return false
}

// constantValue returns a constant with its type.
func (u *unfolder) constantValue(t types.Type, c constant.Value, pos token.Pos) *foldValue {
	t = types.Default(t)
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		u.fail(pos, "a constant of another type")
	}
	var text string
	switch {
	case b.Info()&types.IsBoolean != 0:
		text = c.ExactString()
	case b.Info()&types.IsString != 0:
		text = strconv.Quote(constant.StringVal(c))
	case b.Info()&types.IsInteger != 0:
		text = constant.ToInt(c).ExactString()
	case b.Info()&types.IsFloat != 0:
		text = constant.ToFloat(c).ExactString()
		if num, den, ok := strings.Cut(text, "/"); ok {
			text = num + ".0/" + den + ".0"
		}
	default:
		u.fail(pos, "a complex constant")
	}
	return &foldValue{t: t, truth: c, code: codeOf(u.names.typeName(t) + "(" + text + ")")}
}

func (u *unfolder) truth(b bool) *foldValue {
	return &foldValue{t: types.Typ[types.Bool], truth: constant.MakeBool(b), code: codeOf(strconv.FormatBool(b))}
}

// zero is the value of a new variable of type t.
func (u *unfolder) zero(t types.Type, pos token.Pos) *foldValue {
	if lockType(t) != "" {
		return &foldValue{t: t, truth: constant.MakeBool(false)}
	}
	if u.splits(t) {
		out := &foldValue{kind: structVal, t: t}
		for f := range structOf(t).Fields() {
			if f.Name() == "_" {
				out.elems = append(out.elems, nil)
				continue
			}
			out.elems = append(out.elems, u.zero(f.Type(), pos))
		}
		return out
	}
	switch x := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case x.Info()&types.IsBoolean != 0:
			return u.constantValue(t, constant.MakeBool(false), pos)
		case x.Info()&types.IsString != 0:
			return u.constantValue(t, constant.MakeString(""), pos)
		case x.Info()&types.IsNumeric != 0 && x.Info()&types.IsComplex == 0:
			return u.constantValue(t, constant.MakeInt64(0), pos)
		}
		u.fail(pos, "a variable of type "+t.String())
	case *types.Struct, *types.Array:
		if _, param := types.Unalias(t).(*types.TypeParam); !param {
			return plainValue(t, codeOf(u.names.typeName(t)+"{}"))
		}
	}
	if _, param := types.Unalias(t).(*types.TypeParam); param {
		u.fail(pos, "a type parameter")
	}
	return &foldValue{kind: nilVal, t: t}
}

// code writes v as Go code of its own type.
func (u *unfolder) code(v *foldValue, pos token.Pos) foldCode {
	switch v.kind {
	case codeVal:
		if lockType(v.t) != "" {
			u.fail(pos, "a copy of a lock")
		}
		return v.code
	case nilVal:
		return codeOf(u.names.typeName(v.t) + "(nil)")
	case boxVal:
		return joined(u.names.typeName(v.t)+"(", u.code(v.inner, pos), ")")
	case structVal:
		s := structOf(v.t)
		out := codeOf(u.names.typeName(v.t) + "{")
		first := true
		for i, e := range v.elems {
			if e == nil {
				u.fail(pos, "a struct with a blank field")
			}
			if lockType(e.t) != "" {
				if constant.BoolVal(e.truth) {
					u.fail(pos, "a copy of a lock")
				}
				continue
			}
			if !first {
				out = append(out, foldBit{s: ", "})
			}
			first = false
			out = append(out, foldBit{s: s.Field(i).Name() + ": "})
			out = append(out, u.code(e, pos)...)
		}
		return append(out, foldBit{s: "}"})
	case pointerVal:
		if !v.cell.split && lockType(v.cell.t) == "" && structOf(v.cell.t) != nil {
			u.aliased[v.cell.name] = true
			return foldCode{{s: "(&"}, {v: v.cell.name}, {s: ")"}}
		}
		u.fail(pos, "a pointer to a struct of the rule goes where Vergo cannot follow it")
	case functionVal:
		return u.functionCode(v, pos)
	case contextVal:
		u.contexts = true
		if v.parent == nil {
			return u.rootContext(v)
		}
		u.fail(pos, "a context with a value goes where Vergo cannot follow it")
	case typeVal:
		// We can compare two known types, but cannot emit a reflect.Type
		// for a comparison with a type known only at run time.
		u.fail(pos, "a reflect.Type value goes where Vergo cannot follow it")
	case listVal:
		u.fail(pos, "a list of pointers or functions goes where Vergo cannot follow it")
	case lostVal:
		u.lost(v, pos)
	}
	panic("unreachable")
}

func (u *unfolder) lost(v *foldValue, pos token.Pos) {
	if len(v.ways) == 0 {
		u.fail(pos, "a pointer that depends on what a loop does")
	}
	panic(foldSplit{v.ways})
}

// convert gives v the type t of the place that it goes to.
func (u *unfolder) convert(v *foldValue, t types.Type, pos token.Pos) *foldValue {
	if v.t != nil && types.Identical(v.t, t) || lockType(t) != "" {
		return v
	}
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	if v.kind == nilVal && (v.t == nil || isUntypedNil(v.t) || types.IsInterface(t) == types.IsInterface(v.t)) {
		return &foldValue{kind: nilVal, t: t}
	}
	if types.IsInterface(t) {
		if _, param := types.Unalias(t).(*types.TypeParam); param {
			u.fail(pos, "a type parameter")
		}
		if v.kind == contextVal || v.kind == typeVal || v.kind == boxVal {
			c := *v
			c.t = t
			return &c
		}
		if types.IsInterface(v.t) {
			c := *v
			c.t, c.code = t, joined(u.names.typeName(t)+"(", v.code, ")")
			return &c
		}
		return &foldValue{kind: boxVal, t: t, inner: u.settle(v, pos), from: v.from, heap: v.heap}
	}
	c := *v
	c.t = t
	if v.kind == codeVal {
		if v.truth != nil && isBasic(t) {
			c.code = u.constantValue(t, v.truth, pos).code
		} else {
			c.code = joined(u.names.typeName(t)+"(", v.code, ")")
		}
	}
	return &c
}

func isBasic(t types.Type) bool {
	_, ok := t.Underlying().(*types.Basic)
	return ok
}

func isUntypedNil(t types.Type) bool {
	b, ok := t.(*types.Basic)
	return ok && b.Kind() == types.UntypedNil
}

// settle returns v so that it stays the same whatever changes later.
func (u *unfolder) settle(v *foldValue, pos token.Pos) *foldValue {
	if v == nil {
		return nil
	}
	switch v.kind {
	case codeVal:
		if v.truth != nil || lockType(v.t) != "" || !slices.ContainsFunc(v.code, func(b foldBit) bool { return b.nodes != nil || b.v != "" && !u.fixed[b.v] }) {
			c := *v
			c.from, c.heap = nil, 0
			return &c
		}
		return u.temporary(v.t, v.code, true)
	case boxVal:
		c := *v
		c.inner, c.from, c.heap = u.settle(v.inner, pos), nil, 0
		return &c
	case structVal, listVal:
		c := *v
		c.elems, c.from, c.heap = make([]*foldValue, len(v.elems)), nil, 0
		for i, e := range v.elems {
			c.elems[i] = u.settle(e, pos)
		}
		return &c
	case functionVal:
		c := *v
		c.recv, c.from, c.heap = u.settle(v.recv, pos), nil, 0
		return &c
	case lostVal:
		u.lost(v, pos)
	}
	c := *v
	c.from, c.heap = nil, 0
	return &c
}

// temporary puts code into a new variable that never changes. pure says that the
// code has no effect and cannot panic.
func (u *unfolder) temporary(t types.Type, code foldCode, pure bool) *foldValue {
	name := u.fresh("t")
	u.fixed[name] = true
	u.emit(&foldNode{op: foldSet, to: []string{name}, types: []types.Type{t}, code: code, pure: pure})
	return plainValue(t, foldCode{{v: name}})
}

// load returns what is in c.
func (u *unfolder) load(c *foldCell, pos token.Pos) *foldValue {
	if c.split {
		out := &foldValue{kind: structVal, t: c.t}
		for _, f := range c.fields {
			if f == nil {
				out.elems = append(out.elems, nil)
				continue
			}
			e := u.load(f, pos)
			out.elems = append(out.elems, e)
			out.from = append(out.from, e.from...)
			if e.heap != 0 {
				out.heap = e.heap
			}
		}
		return out
	}
	v := u.st.vals[c]
	if v == nil {
		u.fail(pos, "a variable without a value")
	}
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	out := *v
	out.from = []foldRead{{c.name, u.tick}}
	if _, array := c.t.Underlying().(*types.Array); array || u.aliased[c.name] {
		out.heap = u.heap + 1
	}
	return &out
}

// assign puts v into c.
func (u *unfolder) assign(c *foldCell, v *foldValue, pos token.Pos) {
	if u.st.dead {
		return
	}
	v = u.convert(v, c.t, pos)
	if c.split {
		u.assignFields(c, v, pos)
		return
	}
	u.tick++
	u.wrote[c.name] = u.tick
	if lockType(c.t) != "" {
		if v.truth == nil || constant.BoolVal(v.truth) {
			u.fail(pos, "a copy of a lock")
		}
		if old := u.st.vals[c]; old != nil && (old.kind == lostVal || constant.BoolVal(old.truth)) {
			u.fail(pos, "a write to a lock that the code holds")
		}
		u.st.vals[c] = v
		return
	}
	if !v.written() {
		u.st.vals[c] = u.settle(v, pos)
		return
	}
	if v.kind == boxVal {
		v = u.settle(v, pos)
	}
	u.emit(&foldNode{op: foldSet, to: []string{c.name}, types: []types.Type{c.t}, code: u.code(v, pos), pure: true})
	if v.kind == codeVal && v.truth == nil {
		v = u.self(c)
	}
	u.st.vals[c] = v
	if u.aliased[c.name] {
		u.changes()
	}
}

func (u *unfolder) assignFields(c *foldCell, v *foldValue, pos token.Pos) {
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	if v.kind == codeVal {
		whole := u.settle(v, pos)
		for i, f := range c.fields {
			if f != nil {
				u.assign(f, u.fieldOf(whole, i, pos), pos)
			}
		}
		return
	}
	if v.kind != structVal {
		u.fail(pos, "a struct from an unknown place")
	}
	v = u.settle(v, pos)
	for i, f := range c.fields {
		if f != nil {
			u.assign(f, v.elems[i], pos)
		}
	}
}

// fieldOf returns field i of a struct.
func (u *unfolder) fieldOf(v *foldValue, i int, pos token.Pos) *foldValue {
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	if v.kind == structVal {
		if v.elems[i] == nil {
			u.fail(pos, "a blank field")
		}
		e := *v.elems[i]
		if v.heap != 0 {
			e.heap = v.heap
		}
		return &e
	}
	if v.kind != codeVal {
		u.fail(pos, "a field of an unknown struct")
	}
	f := structOf(v.t).Field(i)
	if lockType(f.Type()) != "" {
		u.fail(pos, "a lock in a struct from an unknown place")
	}
	c := *v
	c.t, c.code = f.Type(), append(slices.Clone(v.code), foldBit{s: "." + f.Name()})
	return &c
}

// check stops at operands that a later one may have changed. Go leaves open which
// of the two comes first.
func (u *unfolder) check(pos token.Pos, vs ...*foldValue) {
	for _, v := range vs {
		if v == nil {
			continue
		}
		if v.heap != 0 && v.heap != u.heap+1 {
			u.fail(pos, "an operand that another one may change")
		}
		for _, r := range v.from {
			if u.wrote[r.name] > r.at {
				u.fail(pos, "an operand that another one changes")
			}
		}
	}
}

// combined is the value of code that reads others.
func combined(t types.Type, code foldCode, vs ...*foldValue) *foldValue {
	out := plainValue(t, code)
	for _, v := range vs {
		if v == nil {
			continue
		}
		out.from = append(out.from, v.from...)
		if v.heap != 0 && (out.heap == 0 || v.heap < out.heap) {
			out.heap = v.heap
		}
	}
	return out
}

// fromMemory puts code that reads a slice, a map or a struct behind an unknown
// pointer into a variable. The read can panic.
func (u *unfolder) fromMemory(t types.Type, code foldCode) *foldValue {
	v := u.temporary(t, code, false)
	v.heap = u.heap + 1
	return v
}

// changes notes a write to memory that several names can lead to.
func (u *unfolder) changes() { u.heap++ }

func codeOf(s string) foldCode { return foldCode{{s: s}} }

// joined puts strings and code together.
func joined(parts ...any) foldCode {
	var out foldCode
	for _, p := range parts {
		switch x := p.(type) {
		case string:
			out = append(out, foldBit{s: x})
		case foldCode:
			out = append(out, x...)
		default:
			panic(fmt.Sprintf("unexpected code %T", p))
		}
	}
	return out
}
