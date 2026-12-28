package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

// expr writes e for a use that can keep the value.
func (u *handedUnit) expr(e ast.Expr) held {
	v := u.peek(e)
	u.escape(v, e.Pos())
	return v
}

// value writes e as a value of the type t.
func (u *handedUnit) value(e ast.Expr, t types.Type) string {
	return u.plain(u.expr(e), t, e.Pos())
}

// glance writes e for a use that is over before anything changes.
func (u *handedUnit) glance(e ast.Expr) string {
	return u.plain(u.peek(e), u.typeOf(e), e.Pos())
}

// escape notes that something can keep v.
func (u *handedUnit) escape(v held, pos token.Pos) {
	if v.at != nil && v.form.kind == plainForm && sharesMemory(v.form.t) {
		u.kill(v.at)
	}
	if v.at != nil && v.form.kind == structForm {
		u.kill(v.at)
	}
	for _, p := range v.views {
		if p.form.kind == listForm {
			u.fail(pos, "slice of an array that something keeps")
		}
		u.kill(p)
	}
}

// sharesMemory reports whether a copy of a value shares memory with it.
func sharesMemory(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return false
	case *types.Struct:
		for f := range u.Fields() {
			if sharesMemory(f.Type()) {
				return true
			}
		}
		return false
	case *types.Array:
		return sharesMemory(u.Elem())
	}
	return true
}

// peek writes e without noting what keeps it.
func (u *handedUnit) peek(e ast.Expr) held {
	info := u.src.info
	tv := info.Types[e]
	t := u.typeOf(e)
	if tv.Value != nil {
		return held{text: u.constantText(tv.Value, t, e.Pos()), form: plain(t), nonNil: true, fresh: true}
	}
	if tv.IsNil() {
		return held{text: "nil", form: plain(t), null: true, fresh: true}
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return u.peek(x.X)
	case *ast.Ident:
		return u.ident(x)
	case *ast.SelectorExpr:
		return u.selector(x)
	case *ast.StarExpr:
		if p := u.placeOf(x); p != nil {
			return u.read(p, e.Pos())
		}
		v := u.peek(x.X)
		if v.form.kind == stateForm {
			return held{text: v.text, form: v.form.pointee()}
		}
		return held{text: "(*" + u.plain(v, u.typeOf(x.X), e.Pos()) + ")", form: plain(t)}
	case *ast.UnaryExpr:
		return u.unary(x)
	case *ast.BinaryExpr:
		return u.binary(x)
	case *ast.CallExpr:
		out := u.call(x, 0)
		if len(out) != 1 {
			u.fail(e.Pos(), "call without one result")
		}
		return out[0]
	case *ast.CompositeLit:
		return u.composite(x)
	case *ast.IndexExpr:
		return u.index(x)
	case *ast.SliceExpr:
		return u.slice(x)
	case *ast.TypeAssertExpr:
		v := u.peek(x.X)
		if v.form.kind != plainForm || v.form.layout != nil {
			if out, ok := u.assert(v, u.typeOf(x.Type)); ok {
				return out
			}
			u.fail(e.Pos(), "type assertion that always fails")
		}
		u.escape(v, e.Pos())
		return held{text: v.text + ".(" + u.h.typeName(t) + ")", form: plain(t)}
	}
	u.fail(e.Pos(), "expression %T in a function that changes its arguments", e)
	return held{}
}

// assert is the result of v.(t) for a value whose type is known.
func (u *handedUnit) assert(v held, t types.Type) (held, bool) {
	dynamic := v.form.t
	if v.form.kind == stateForm || v.form.kind == plainForm {
		dynamic = types.NewPointer(v.form.t)
		if v.form.kind == plainForm {
			dynamic = v.form.t
		}
	}
	if v.form.kind == knownForm {
		if v.form.known == nil {
			return held{}, false
		}
		dynamic = v.form.known.Type()
	}
	if i, ok := t.Underlying().(*types.Interface); ok {
		return v, types.Implements(dynamic, i)
	}
	return v, types.Identical(dynamic, t)
}

func (u *handedUnit) ident(x *ast.Ident) held {
	o := u.src.info.Uses[x]
	if s := u.slots[o]; s != nil {
		if s.form.kind == knownForm {
			return held{form: s.form, text: s.text, known: s.form.known}
		}
		return u.read(&handedPlace{slot: s, text: s.text, form: s.form}, x.Pos())
	}
	switch o := o.(type) {
	case *types.Var:
		if o.Pkg() != nil && o.Parent() == o.Pkg().Scope() {
			return held{text: u.h.object(o), form: plain(o.Type()), known: o, nonNil: u.h.table.setToError(o)}
		}
	case *types.Func:
		if len(typeParameters(o)) == 0 {
			return held{text: u.h.object(o), form: plain(o.Type())}
		}
	}
	u.fail(x.Pos(), "use of %s", x.Name)
	return held{}
}

// setToError reports whether a package variable starts with a new error.
func (t *sourceTable) setToError(v *types.Var) bool {
	src := t.packages[v.Pkg()]
	if src == nil {
		return false
	}
	for _, i := range src.info.InitOrder {
		if len(i.Lhs) == 1 && i.Lhs[0] == v {
			call, ok := ast.Unparen(i.Rhs).(*ast.CallExpr)
			return ok && createsError(staticFunction(src.info, ast.Unparen(call.Fun)))
		}
	}
	return false
}

func createsError(f *types.Func) bool {
	return f != nil && (f.FullName() == "errors.New" || f.FullName() == "fmt.Errorf")
}

// read is the value of a place.
func (u *handedUnit) read(p *handedPlace, pos token.Pos) held {
	if p.slot.root().gone {
		u.fail(pos, "use of a struct that is a part of another one")
	}
	if p.form.kind != stateForm {
		u.touch(p.slot, false, pos)
	}
	v := held{text: p.text, form: p.form, at: p, nonNil: p.form.kind == stateForm}
	if p.text == p.slot.text {
		v.isNil, v.views, v.alone = p.slot.isNil, p.slot.views, p.slot.alone
		v.nonNil = v.nonNil || u.nonNil[p.slot]
	}
	return v
}

// placeOf returns the part of a variable that e names, or nil.
func (u *handedUnit) placeOf(e ast.Expr) *handedPlace {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return u.placeOf(x.X)
	case *ast.Ident:
		if s := u.slots[u.src.info.Uses[x]]; s != nil && s.form.kind != knownForm {
			return &handedPlace{slot: s, text: s.text, form: s.form}
		}
	case *ast.StarExpr:
		p := u.placeOf(x.X)
		if p == nil {
			return nil
		}
		return u.behind(p, x.Pos())
	case *ast.SelectorExpr:
		sel := u.src.info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal {
			return nil
		}
		p := u.placeOf(x.X)
		if p == nil {
			return nil
		}
		for _, i := range sel.Index() {
			p = u.step(p, i, x.Pos())
			if p == nil {
				return nil
			}
		}
		return p
	case *ast.IndexExpr:
		if u.src.info.Types[x.X].Type == nil || !isArrayType(u.typeOf(x.X)) {
			return nil
		}
		p := u.placeOf(x.X)
		if p == nil {
			return nil
		}
		elem := u.typeOf(x.X).Underlying().(*types.Array).Elem()
		return &handedPlace{slot: p.slot, text: p.text + "[" + u.bound(x.Index) + "]", form: plain(elem), through: p.through, loose: p.loose}
	}
	return nil
}

// behind is what the pointer at p leads to.
func (u *handedUnit) behind(p *handedPlace, pos token.Pos) *handedPlace {
	out := *p
	switch {
	case p.form.kind == stateForm:
		out.form = p.form.pointee()
		out.through = p.through || p.text != p.slot.text
	case p.form.kind == plainForm && isPointerType(p.form.t):
		elem := p.form.t.Underlying().(*types.Pointer).Elem()
		out.text, out.form = "(*"+p.text+")", plain(elem)
		if p.form.layout != nil {
			out.form = form{kind: structForm, t: elem, layout: p.form.layout}
		}
		out.through, out.loose = true, true
	default:
		u.fail(pos, "pointer of another kind")
	}
	return &out
}

// step is the field i of the struct at p, or of the one that it points to. It is
// nil for a field that the code always has the same value for.
func (u *handedUnit) step(p *handedPlace, i int, pos token.Pos) *handedPlace {
	text := p.text
	if p.form.kind == stateForm || p.form.kind == plainForm && isPointerType(p.form.t) {
		p = u.behind(p, pos)
	}
	s := structOf(p.form.t)
	if s == nil || p.form.kind != plainForm && p.form.kind != structForm {
		u.fail(pos, "field of another kind of value")
	}
	f := p.form.field(i)
	if f.kind == knownForm {
		return nil
	}
	return &handedPlace{slot: p.slot, text: text + "." + s.Field(i).Name(), form: f, through: p.through, loose: p.loose}
}

// member is the field i of a value that is not a variable.
func (u *handedUnit) member(v held, i int, pos token.Pos) held {
	if v.at != nil && v.form.kind != knownForm {
		if p := u.step(v.at, i, pos); p != nil {
			return u.read(p, pos)
		}
	}
	f := v.form
	switch {
	case f.kind == stateForm:
		f = f.pointee()
	case f.kind == plainForm && isPointerType(f.t):
		elem := f.t.Underlying().(*types.Pointer).Elem()
		f = form{t: elem}
		if v.form.layout != nil {
			f = form{kind: structForm, t: elem, layout: v.form.layout}
		}
	}
	s := structOf(f.t)
	if s == nil || f.kind == knownForm || f.kind == listForm {
		u.fail(pos, "field of another kind of value")
	}
	field := f.field(i)
	if field.kind == knownForm {
		return held{form: field, known: field.known}
	}
	if len(v.moves) != 0 {
		u.fail(pos, "field of a new struct that holds a variable")
	}
	return held{text: v.text + "." + s.Field(i).Name(), form: field, nonNil: field.kind == stateForm}
}

func (u *handedUnit) selector(x *ast.SelectorExpr) held {
	sel := u.src.info.Selections[x]
	if sel == nil {
		return u.ident(x.Sel)
	}
	if sel.Kind() != types.FieldVal {
		u.fail(x.Pos(), "method as a value")
	}
	if p := u.placeOf(x); p != nil {
		return u.read(p, x.Pos())
	}
	var v held
	if p := u.placeOf(x.X); p != nil {
		v = held{text: p.text, form: p.form, at: p} // This does not read all of it.
	} else {
		v = u.peek(x.X)
	}
	for _, i := range sel.Index() {
		v = u.member(v, i, x.Pos())
	}
	return v
}

func (u *handedUnit) unary(x *ast.UnaryExpr) held {
	t := u.typeOf(x)
	switch x.Op {
	case token.AND:
		if p := u.placeOf(x.X); p != nil {
			f := p.form
			if f.kind != plainForm && f.kind != structForm || f.layout != nil && f.kind == plainForm {
				u.fail(x.Pos(), "address of this variable")
			}
			return held{text: p.text, form: form{kind: stateForm, t: f.t, layout: f.layout}, at: p, nonNil: true}
		}
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); !ok {
			u.fail(x.Pos(), "address of an element")
		}
		v := u.peek(x.X)
		v.form = form{kind: stateForm, t: v.form.t, layout: v.form.layout}
		v.nonNil = true
		return v
	case token.ARROW:
		u.fail(x.Pos(), "channel")
	case token.NOT:
		v := u.peek(x.X)
		if v.form.truth != nil {
			return truth(!constant.BoolVal(v.form.truth))
		}
		return held{text: "(!" + v.text + ")", form: plain(t)}
	}
	return held{text: "(" + x.Op.String() + u.glance(x.X) + ")", form: plain(t)}
}

func (u *handedUnit) binary(x *ast.BinaryExpr) held {
	t := u.typeOf(x)
	info := u.src.info
	switch x.Op {
	case token.LAND, token.LOR:
		return u.sequence(x, t)
	case token.EQL, token.NEQ:
		for _, pair := range [][2]ast.Expr{{x.X, x.Y}, {x.Y, x.X}} {
			if !info.Types[pair[1]].IsNil() {
				continue
			}
			v := u.peek(pair[0])
			equal := x.Op == token.EQL
			_, list := v.form.t.Underlying().(*types.Slice)
			switch {
			case v.null:
				return truth(equal)
			case v.form.kind != plainForm, list && v.nonNil:
				return truth(!equal)
			case v.isNil != "" && equal:
				return held{text: v.isNil, form: plain(t)}
			case v.isNil != "":
				return held{text: "(!" + v.isNil + ")", form: plain(t)}
			}
			return held{text: "(" + v.text + " " + x.Op.String() + " nil)", form: plain(t)}
		}
	}
	a, b := u.glance(x.X), u.glance(x.Y)
	return held{text: "(" + a + " " + x.Op.String() + " " + b + ")", form: plain(t)}
}

// sequence writes && and ||, whose right side runs only in some cases.
func (u *handedUnit) sequence(x *ast.BinaryExpr, t types.Type) held {
	and := x.Op == token.LAND
	start := len(u.accesses)
	a := u.peek(x.X)
	if a.form.truth != nil {
		if constant.BoolVal(a.form.truth) != and {
			return a
		}
		return u.peek(x.Y)
	}
	before, left := u.accesses[:start:start], u.accesses[start:]
	u.accesses = nil
	old := u.nonNil
	if o := errorTest(u.src.info, x.X, !and); o != nil && u.slots[o] != nil {
		u.nonNil = cloneWith(old, u.slots[o])
	}
	var b held
	lines := u.aside(func() { b = u.peek(x.Y) })
	u.nonNil = old
	right := u.accesses
	u.accesses = before
	text := "(" + a.text + " " + x.Op.String() + " " + b.text + ")"
	if b.form.truth != nil {
		text = "(" + a.text + " " + x.Op.String() + " " + b.form.truth.ExactString() + ")"
	}
	if lines != "" {
		name := u.temp(a.text)
		test := name
		if !and {
			test = "!" + name
		}
		value := b.text
		if b.form.truth != nil {
			value = b.form.truth.ExactString()
		}
		u.line("if %s {\n%s%s = %s\n}", test, lines, name, value)
		text = name
		for i := range left {
			left[i].sealed = true
		}
		for i := range right {
			right[i].sealed = true
		}
	}
	// Both sides can clash with the rest of the statement, but not with each other.
	for _, a := range append(left, right...) {
		for _, b := range before {
			if a.slot == b.slot && (a.change && !b.change && !b.sealed || b.change && !a.change) {
				u.fail(x.Pos(), "statement that reads and changes %s", a.slot.text)
			}
		}
	}
	u.accesses = append(append(before, left...), right...)
	return held{text: text, form: plain(t)}
}

func cloneWith(m map[*handedSlot]bool, s *handedSlot) map[*handedSlot]bool {
	out := map[*handedSlot]bool{s: true}
	for k := range m {
		out[k] = true
	}
	return out
}

// errorTest returns the variable x if e is x != nil, or x == nil for equal.
func errorTest(info *types.Info, e ast.Expr, equal bool) types.Object {
	x, ok := ast.Unparen(e).(*ast.BinaryExpr)
	want := token.NEQ
	if equal {
		want = token.EQL
	}
	if !ok || x.Op != want || !info.Types[x.Y].IsNil() {
		return nil
	}
	id, ok := ast.Unparen(x.X).(*ast.Ident)
	if !ok || !types.IsInterface(info.TypeOf(id)) {
		return nil
	}
	return info.Uses[id]
}

func (u *handedUnit) composite(x *ast.CompositeLit) held {
	t := u.typeOf(x)
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		// An element of a list of pointers leaves out the type.
		v := u.compositeOf(x, ptr.Elem())
		v.form = form{kind: stateForm, t: v.form.t, layout: v.form.layout}
		return v
	}
	return u.compositeOf(x, t)
}

func (u *handedUnit) compositeOf(x *ast.CompositeLit, t types.Type) held {
	if structOf(t) == nil {
		return u.elements(x, t)
	}
	s := structOf(t)
	values := make([]held, s.NumFields())
	fields := make([]form, s.NumFields())
	texts := make([]string, s.NumFields())
	set := make([]bool, s.NumFields())
	out := held{literal: true, nonNil: true, owned: map[string]bool{}}
	for i, e := range x.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			key := u.src.info.Uses[kv.Key.(*ast.Ident)].(*types.Var)
			for j := range s.NumFields() {
				if s.Field(j) == key || s.Field(j).Name() == key.Name() {
					i = j
				}
			}
			e = kv.Value
		}
		values[i], set[i] = u.peek(e), true
		ft := s.Field(i).Type()
		fields[i], texts[i] = u.bind(&values[i], ft, e.Pos())
		if u.h.lists[s.Field(i)] {
			fields[i] = form{kind: listForm, t: ft}
			texts[i] = u.listValue(values[i], ft, e.Pos())
		}
		path := "." + s.Field(i).Name()
		if v := values[i]; v.at == nil && len(v.views) == 0 {
			if v.fresh && fields[i].kind == plainForm {
				out.owned[path] = true
			}
			clonePaths(v.owned, path, out.owned)
		} else if v.at != nil && (fields[i].kind == structForm || fields[i].kind == stateForm) {
			owned, given := u.kept(v.at.text)
			for p := range given {
				delete(owned, p)
			}
			clonePaths(owned, path, out.owned)
		}
		u.escape(values[i], e.Pos())
		if fields[i].kind == stateForm || fields[i].linear() {
			out.moves = append(out.moves, u.moveOut(values[i], "."+s.Field(i).Name(), e.Pos())...)
		}
	}
	for i := range fields {
		if !set[i] {
			fields[i] = u.h.emptyForm(s.Field(i).Type(), s.Field(i), x.Pos())
			path := "." + s.Field(i).Name()
			if _, ok := s.Field(i).Type().Underlying().(*types.Slice); ok && fields[i].kind == plainForm {
				out.owned[path] = true
			}
			for _, below := range slicePaths(fields[i], path, 0) {
				out.owned[below] = true
			}
			if fields[i].kind != plainForm {
				texts[i], set[i] = u.h.zero(fields[i], x.Pos()), true
			}
		}
	}
	name := ""
	out.form = plain(t)
	if u.h.usesFields(t) {
		if l := u.h.layoutOf(t, fields, x.Pos()); l != nil {
			out.form = form{kind: structForm, t: t, layout: l}
			name = l.name
		}
	}
	if name == "" {
		name = u.h.typeName(t)
	}
	var parts []string
	for i := range fields {
		if set[i] && fields[i].kind != knownForm {
			parts = append(parts, s.Field(i).Name()+": "+texts[i])
		}
	}
	out.text = name + "{" + strings.Join(parts, ", ") + "}"
	return out
}

// moveOut makes v a part of a struct at path. A variable that held it has no
// meaning until the struct gets a name.
func (u *handedUnit) moveOut(v held, path string, pos token.Pos) []move {
	if v.at != nil {
		s := v.at.owner()
		if s.text != v.at.text || s.home != nil {
			u.fail(pos, "struct that has two places")
		}
		if s.gone {
			u.fail(pos, "use of a struct that is a part of another one")
		}
		s.gone = true
		u.kill(v.at)
		out := []move{{s, path}}
		return out
	}
	var out []move
	for _, m := range v.moves {
		out = append(out, move{m.slot, path + m.path})
	}
	return out
}

// elements writes a literal of a list, an array or a map.
func (u *handedUnit) elements(x *ast.CompositeLit, t types.Type) held {
	var elem types.Type
	var key types.Type
	switch c := t.Underlying().(type) {
	case *types.Slice:
		elem = c.Elem()
	case *types.Array:
		elem = c.Elem()
	case *types.Map:
		elem, key = c.Elem(), c.Key()
	default:
		u.fail(x.Pos(), "literal of this type")
	}
	var parts []string
	for _, e := range x.Elts {
		part := ""
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if key == nil {
				part = u.src.info.Types[kv.Key].Value.ExactString() + ": "
			} else {
				part = u.value(kv.Key, key) + ": "
			}
			e = kv.Value
		}
		parts = append(parts, part+u.value(e, elem))
	}
	return held{text: u.h.typeName(t) + "{" + strings.Join(parts, ", ") + "}", form: plain(t), fresh: true, nonNil: true, literal: true}
}

// listValue writes the slice that stands for an array with the value v.
func (u *handedUnit) listValue(v held, t types.Type, pos token.Pos) string {
	a := t.Underlying().(*types.Array)
	list := "[]" + u.h.typeName(a.Elem())
	if v.form.kind == listForm {
		return "append(" + list + "(nil), " + v.text + "...)"
	}
	if a.Len() > 64 {
		u.fail(pos, "copy of a long array")
	}
	name := u.temp(u.plain(v, t, pos))
	parts := make([]string, a.Len())
	for i := range parts {
		parts[i] = name + "[" + strconv.Itoa(i) + "]"
	}
	return list + "{" + strings.Join(parts, ", ") + "}"
}

func (u *handedUnit) index(x *ast.IndexExpr) held {
	t := u.typeOf(x)
	if p := u.placeOf(x); p != nil {
		return u.read(p, x.Pos())
	}
	if tv := u.src.info.Types[x.X]; !tv.IsValue() {
		u.fail(x.Pos(), "generic function as a value")
	}
	base := u.peek(x.X)
	key := types.Type(types.Typ[types.Int])
	if m, ok := base.form.t.Underlying().(*types.Map); ok {
		key = m.Key()
	}
	text := base.text
	if base.form.kind != listForm {
		text = u.plain(base, u.typeOf(x.X), x.Pos())
	}
	if base.literal {
		text = "(" + text + ")"
	}
	return held{text: text + "[" + u.value(x.Index, key) + "]", form: plain(t)}
}

// bound writes an index. In the arguments of a call that can fill a slice, it is
// a variable or a constant.
// notEmpty reports whether a slice expression has at least one element unless it
// panics, as b[i:i+4] does. Then it is not nil.
func (u *handedUnit) notEmpty(x *ast.SliceExpr) bool {
	if x.High == nil {
		return false
	}
	if x.Low == nil {
		return u.aboveZero(x.High)
	}
	if lo, hi := u.src.info.Types[x.Low].Value, u.src.info.Types[x.High].Value; lo != nil && hi != nil {
		return constant.Compare(lo, token.LSS, hi)
	}
	sum, ok := ast.Unparen(x.High).(*ast.BinaryExpr)
	return ok && sum.Op == token.ADD && types.ExprString(sum.X) == types.ExprString(x.Low) && !hasCall(x.Low) && u.aboveZero(sum.Y)
}

// aboveZero reports whether e is a whole number that is known to be positive.
func (u *handedUnit) aboveZero(e ast.Expr) bool {
	if v := u.src.info.Types[e].Value; v != nil {
		return v.Kind() == constant.Int && constant.Sign(v) > 0
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	o := u.src.info.Uses[id]
	s := u.slots[o]
	return s != nil && s.form.size && !u.assigned(o)
}

func hasCall(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		_, call := n.(*ast.CallExpr)
		found = found || call
		return !found
	})
	return found
}

func (u *handedUnit) bound(e ast.Expr) string {
	if e == nil {
		return ""
	}
	if v := u.src.info.Types[e].Value; v != nil {
		return v.ExactString()
	}
	text := u.glance(e)
	if u.steady {
		return u.temp(text)
	}
	return text
}

func (u *handedUnit) slice(x *ast.SliceExpr) held {
	if x.Slice3 {
		u.fail(x.Pos(), "slice expression with a capacity")
	}
	t := u.typeOf(x)
	var base held
	if p := u.placeOf(x.X); p != nil {
		if p.form.kind == plainForm && isArrayType(p.form.t) || isPointerType(p.form.t) && p.form.kind != listForm {
			u.fail(x.Pos(), "slice of an array behind a pointer")
		}
		base = u.read(p, x.Pos())
	} else {
		base = u.peek(x.X)
	}
	if base.form.kind != listForm && base.form.kind != plainForm || base.form.layout != nil {
		u.fail(x.Pos(), "slice of this value")
	}
	lo, hi := u.bound(x.Low), u.bound(x.High)
	if lo == "0" {
		lo = ""
	}
	out := held{text: base.text, form: plain(t), nonNil: base.nonNil || base.form.kind == listForm, isNil: base.isNil, fresh: base.fresh && base.at == nil, views: base.views}
	if u.notEmpty(x) {
		out.nonNil, out.isNil = true, ""
	}
	if lo != "" || hi != "" {
		out.text = base.text + "[" + lo + ":" + hi + "]"
	}
	if base.literal {
		out.text = "(" + base.text + ")[" + lo + ":" + hi + "]"
	}
	if base.at != nil && !isString(base.form.t) {
		out.views = append(out.views[:len(out.views):len(out.views)], base.at)
		out.window = &window{base.at, lo, hi}
	}
	return out
}

func isString(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// bind returns the form of v for a variable of the type t, and its text.
func (u *handedUnit) bind(v *held, t types.Type, pos token.Pos) (form, string) {
	if v.null {
		return plain(t), "nil"
	}
	iface := types.IsInterface(t)
	switch v.form.kind {
	case stateForm:
		if isPointerType(t) || iface && keepsForm(*v, t) {
			f := v.form
			f.hides = iface
			return f, v.text
		}
	case structForm:
		if !iface || keepsForm(*v, t) {
			f := v.form
			f.hides = iface
			return f, v.text
		}
	case knownForm:
		if v.form.truth == nil && iface {
			return v.form, ""
		}
	case plainForm:
		if v.form.layout != nil {
			return v.form, v.text
		}
		if o, ok := v.known.(*types.Var); ok && iface && o.Pkg().Path() == "encoding/binary" {
			return form{kind: knownForm, t: o.Type(), known: o}, ""
		}
	}
	return plain(t), u.plain(*v, t, pos)
}
