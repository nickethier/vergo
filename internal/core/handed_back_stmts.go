package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"strconv"
	"strings"
)

// block writes the statements of one block. It reports whether nothing after
// them runs.
func (u *handedUnit) block(list []ast.Stmt) bool {
	u.depth++
	u.undo = append(u.undo, nil)
	ended := u.statements(list)
	u.leave(ended)
	return ended
}

// leave ends the innermost block.
func (u *handedUnit) leave(ended bool) {
	last := u.undo[len(u.undo)-1]
	for i := len(last) - 1; i >= 0; i-- {
		if last[i].line != nil && !ended {
			u.line("%s", last[i].line())
		}
		last[i].restore()
	}
	u.undo = u.undo[:len(u.undo)-1]
	u.depth--
}

func (u *handedUnit) statements(list []ast.Stmt) bool {
	for i, s := range list {
		g := u.guard
		if g != nil {
			test, ok := s.(*ast.IfStmt)
			if !ok || test.Init != nil || test.Else != nil || g.err == nil || errorTest(u.src.info, test.Cond, false) != g.err {
				u.fail(g.pos, "change of a struct that a call returns, without a test of the error first")
			}
		}
		u.accesses, u.guard = nil, nil
		u.knownNil, u.madeNil = u.madeNil, nil
		if i+1 < len(list) {
			if test, ok := list[i+1].(*ast.IfStmt); ok && test.Init == nil {
				u.awaitTest(s, test)
			}
		}
		ended := u.stmt(s)
		if g != nil {
			test := s.(*ast.IfStmt)
			n := len(test.Body.List)
			if n == 0 || !leavesBlock(test.Body.List[n-1]) {
				u.fail(g.pos, "change of a struct that a call returns, without a test of the error first")
			}
			u.line("%s = *%s", g.slot.text, g.text)
			g.slot.gone = false
			u.give(g.slot.text, g.owned)
		}
		if ended {
			return true
		}
	}
	if u.guard != nil {
		u.fail(u.guard.pos, "change of a struct that a call returns, without a test of the error first")
	}
	return false
}

func leavesBlock(s ast.Stmt) bool {
	switch x := s.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return x.Tok == token.BREAK || x.Tok == token.CONTINUE
	}
	return false
}

// flow is what the code knows at one point.
type flow struct {
	fresh  map[string]bool
	nonNil map[*handedSlot]bool
}

func (u *handedUnit) flow() flow { return flow{maps.Clone(u.fresh), maps.Clone(u.nonNil)} }

func (u *handedUnit) follow(f flow) {
	u.fresh, u.nonNil = map[string]bool{}, map[*handedSlot]bool{}
	maps.Copy(u.fresh, f.fresh)
	maps.Copy(u.nonNil, f.nonNil)
}

// meet keeps what is true at the end of every branch.
func meet(ends []flow) flow {
	out := flow{map[string]bool{}, map[*handedSlot]bool{}}
	if len(ends) == 0 {
		return out
	}
	for k := range ends[0].fresh {
		all := ends[0].fresh[k]
		for _, e := range ends[1:] {
			all = all && e.fresh[k]
		}
		if all {
			out.fresh[k] = true
		}
	}
	for k := range ends[0].nonNil {
		all := true
		for _, e := range ends[1:] {
			all = all && e.nonNil[k]
		}
		if all {
			out.nonNil[k] = true
		}
	}
	return out
}

func (u *handedUnit) stmt(s ast.Stmt) bool {
	switch x := s.(type) {
	case nil, *ast.EmptyStmt:
	case *ast.BlockStmt:
		u.line("{")
		ended := u.block(x.List)
		u.line("}")
		return ended
	case *ast.ExprStmt:
		call, ok := ast.Unparen(x.X).(*ast.CallExpr)
		if !ok {
			u.fail(x.Pos(), "statement that is not a call")
		}
		out := u.call(call, 0)
		if len(out) == 1 && strings.HasSuffix(out[0].text, ")") && out[0].form.kind != knownForm {
			u.line("_ = %s", out[0].text)
		}
		return isPanicCall(u.src.info, call)
	case *ast.AssignStmt:
		u.assignment(x)
	case *ast.IncDecStmt:
		op := token.ADD_ASSIGN
		if x.Tok == token.DEC {
			op = token.SUB_ASSIGN
		}
		u.update(x.X, op, "1", x.Pos())
	case *ast.DeclStmt:
		u.declaration(x.Decl.(*ast.GenDecl))
	case *ast.ReturnStmt:
		u.returnStmt(x)
		return true
	case *ast.IfStmt:
		return u.ifStmt(x)
	case *ast.ForStmt:
		return u.forStmt(x, "")
	case *ast.RangeStmt:
		u.rangeStmt(x, "")
	case *ast.SwitchStmt:
		return u.switchStmt(x, "")
	case *ast.TypeSwitchStmt:
		return u.typeSwitch(x, "")
	case *ast.LabeledStmt:
		switch y := x.Stmt.(type) {
		case *ast.ForStmt:
			return u.forStmt(y, x.Label.Name)
		case *ast.RangeStmt:
			u.rangeStmt(y, x.Label.Name)
		case *ast.SwitchStmt:
			return u.switchStmt(y, x.Label.Name)
		default:
			u.fail(x.Pos(), "label")
		}
	case *ast.BranchStmt:
		return u.branch(x)
	default:
		u.fail(s.Pos(), "statement %T in a function that changes its arguments", s)
	}
	return false
}

func isPanicCall(info *types.Info, x *ast.CallExpr) bool {
	id, ok := ast.Unparen(x.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := info.Uses[id].(*types.Builtin)
	return ok && b.Name() == "panic"
}

func (u *handedUnit) branch(x *ast.BranchStmt) bool {
	if x.Tok == token.FALLTHROUGH {
		u.line("fallthrough")
		return false
	}
	if x.Tok == token.GOTO {
		u.fail(x.Pos(), "goto")
	}
	for i := len(u.targets) - 1; i >= 0; i-- {
		t := u.targets[i]
		if x.Label != nil && x.Label.Name != t.label || x.Label == nil && x.Tok == token.CONTINUE && !t.loop {
			continue
		}
		for d := len(u.undo) - 1; d >= t.depth; d-- {
			for j := len(u.undo[d]) - 1; j >= 0; j-- {
				if line := u.undo[d][j].line; line != nil {
					u.line("%s", line())
				}
			}
		}
		u.targets[i].left = append(t.left, u.flow())
		break
	}
	label := ""
	if x.Label != nil {
		label = " " + x.Label.Name
	}
	u.line("%s%s", x.Tok, label)
	return true
}

// define declares a variable with the value v. t is its type in the source.
func (u *handedUnit) define(id *ast.Ident, v held, t types.Type) {
	pos := id.Pos()
	o := u.src.info.Defs[id]
	if id.Name == "_" || o == nil {
		if v.form.kind == plainForm && !v.null && v.form.layout == nil {
			u.line("_ = %s", v.text)
		}
		return
	}
	if v.form.kind == knownForm && v.form.truth != nil && !u.assigned(o) {
		u.slots[o] = &handedSlot{obj: o, param: -1, form: v.form, text: v.form.truth.ExactString()}
		return
	}
	if u.arrays[o] {
		text := u.listValue(v, t, pos)
		s := u.declare(o, form{kind: listForm, t: t}, id.Name)
		u.line("var %s %s = %s", s.text, u.h.text(s.form), text)
		return
	}
	f, text := v.form, v.text
	pointer := isPointerType(t)
	switch {
	case v.null:
		f, text = plain(t), "nil"
	case f.kind == stateForm && v.at != nil:
		// Both names are the same pointer.
		if v.at.slot.gone || u.assigned(o) {
			u.fail(pos, "second name for a struct that changes")
		}
		v.at.slot.root().shared = true
		s := &handedSlot{obj: o, param: -1, form: f, text: v.at.text, home: v.at.slot, shared: true}
		s.form.hides = types.IsInterface(t)
		u.slots[o] = s
		return
	case f.kind == stateForm && pointer && f.layout == nil && !u.states[o] && len(v.moves) == 0 && u.h.packageStruct(f.t):
		// It stays a pointer unless something changes the struct.
		text = u.address(v)
		f = plain(t)
		v.alone = true
	case f.kind == plainForm && pointer && u.states[o]:
		if !v.alone {
			u.fail(pos, "change of a struct that something else can point to")
		}
		elem := t.Underlying().(*types.Pointer).Elem()
		sf := form{kind: stateForm, t: elem, layout: f.layout}
		s := u.declare(o, sf, id.Name)
		u.line("var %s %s", s.text, u.h.text(sf))
		if v.nonNil {
			u.line("%s = *%s", s.text, v.text)
			u.give(s.text, v.owned)
			return
		}
		s.gone = true
		u.guard = &guard{slot: s, text: v.text, pos: pos, owned: v.owned}
		return
	default:
		f, text = u.bind(&v, t, pos)
		if v.at != nil && f.kind == structForm && f.linear() {
			u.fail(pos, "copy of a struct that holds a reader")
		}
	}
	if f.kind == knownForm {
		if u.assigned(o) {
			u.fail(pos, "variable with several known values")
		}
		u.slots[o] = &handedSlot{obj: o, param: -1, form: f}
		return
	}
	s := u.declare(o, f, id.Name)
	u.line("var %s %s = %s", s.text, u.h.text(f), text)
	u.settle(s, v, pos)
	s.alone = v.alone && f.kind == plainForm && !u.assigned(o)
}

// packageStruct reports whether the models can have pointers to t.
func (h *handed) packageStruct(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	return ok && packageType(named)
}

// settle notes what a variable knows about its new value.
func (u *handedUnit) settle(s *handedSlot, v held, pos token.Pos) {
	at := &handedPlace{slot: s, text: s.text, form: s.form}
	u.settleAt(at, v, pos)
	if _, list := s.form.t.Underlying().(*types.Slice); list && u.nils[s.obj] {
		value := ""
		switch {
		case v.null:
			value = "true"
		case v.isNil != "":
			value = v.isNil
		case v.nonNil:
			value = "false"
		}
		switch {
		case s.isNil != "" && value == "":
			u.fail(pos, "slice that may be nil")
		case s.isNil != "":
			u.line("%s = %s", s.isNil, value)
		case value != "":
			s.isNil = u.h.name("isNil")
			u.line("var %s bool = %s", s.isNil, value)
		}
	}
	for _, m := range v.moves {
		m := m
		old, home := m.slot.text, m.slot.home
		others := map[*handedSlot]string{} // what is a part of it, or another name for it
		for _, o := range u.slots {
			if o != m.slot && o.root() == m.slot {
				others[o] = o.text
				o.text = s.text + m.path + strings.TrimPrefix(o.text, old)
			}
		}
		m.slot.text, m.slot.home, m.slot.gone = s.text+m.path, s, false
		u.undo[len(u.undo)-1] = append(u.undo[len(u.undo)-1], undo{
			line: func() string { return old + " = " + m.slot.text },
			restore: func() {
				m.slot.text, m.slot.home = old, home
				for o, text := range others {
					o.text = text
				}
			},
		})
	}
}

// settleAt notes who shares the memory of the value v, which is now at p.
func (u *handedUnit) settleAt(p *handedPlace, v held, pos token.Pos) {
	u.renew(p.text, func() { u.settleValue(p, v, pos) })
}

func (u *handedUnit) settleValue(p *handedPlace, v held, pos token.Pos) {
	if !sharesMemory(p.form.t) || p.form.kind == listForm {
		return
	}
	own := u.fresh[p.text]
	u.kill(p)
	_, list := p.form.t.Underlying().(*types.Slice)
	if !list {
		u.escape(v, pos)
		if v.at == nil {
			u.give(p.text, v.owned)
		}
		return
	}
	if len(v.views) != 0 && v.at == nil && own {
		same := true
		for _, w := range v.views {
			same = same && w.text == p.text
		}
		if same {
			u.fresh[p.text] = true // such as b = append(b, x)
			return
		}
	}
	for _, w := range v.views {
		if w.form.kind != listForm {
			u.kill(w)
			continue
		}
		if p.text != p.slot.text || p.slot.param >= 0 || u.assigned(p.slot.obj) {
			u.fail(pos, "slice of an array that something keeps")
		}
		w := w
		u.borrowed[w.text]++
		p.slot.views = append(p.slot.views, w)
		u.undo[len(u.undo)-1] = append(u.undo[len(u.undo)-1], undo{restore: func() { u.borrowed[w.text]-- }})
	}
	if v.at != nil {
		u.kill(v.at)
		if len(v.at.slot.views) != 0 && v.at.text == v.at.slot.text {
			return
		}
	}
	if v.fresh && v.at == nil && len(v.views) == 0 {
		u.fresh[p.text] = true
	}
}

// assigned reports whether the function gives a variable another value later.
func (u *handedUnit) assigned(o types.Object) bool {
	if u.changed == nil {
		u.changed = map[types.Object]bool{}
		note := func(e ast.Expr) {
			if id, ok := ast.Unparen(e).(*ast.Ident); ok && u.src.info.Uses[id] != nil {
				u.changed[u.src.info.Uses[id]] = true
			}
		}
		ast.Inspect(u.decl.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, e := range x.Lhs {
					note(e)
				}
			case *ast.IncDecStmt:
				note(x.X)
			case *ast.RangeStmt:
				if x.Key != nil {
					note(x.Key)
				}
				if x.Value != nil {
					note(x.Value)
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					note(x.X)
				}
			}
			return true
		})
	}
	return u.changed[o]
}

// assign gives a part of a variable, or an element, the value v.
func (u *handedUnit) assign(e ast.Expr, v held, t types.Type) {
	pos := e.Pos()
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && id.Name == "_" {
		if v.form.kind == plainForm && !v.null && v.form.layout == nil {
			u.line("_ = %s", v.text)
		}
		return
	}
	p := u.placeOf(e)
	if p == nil {
		u.assignElement(e, v, t)
		return
	}
	root := p.slot.root()
	if root.gone {
		u.fail(pos, "use of a struct that is a part of another one")
	}
	if u.src.info.Types[e].Type != nil {
		if x, ok := ast.Unparen(e).(*ast.IndexExpr); ok && u.placeOf(x.X).form.kind == listForm {
			u.setListElement(u.placeOf(x.X), p, u.plain(v, t, pos), pos)
			return
		}
	}
	var text string
	switch p.form.kind {
	case listForm:
		text = u.listValue(v, t, pos)
		if !u.isFresh(p) {
			u.fail(pos, "change of an array that a slice shares")
		}
		for _, l := range u.loops {
			l.replaced[p.text] = true
		}
	case stateForm:
		if v.form.kind != stateForm || v.at != nil || len(v.moves) != 0 || !u.h.same(v.form, p.form) || root.shared || p.slot.home != nil || p.slot.param >= 0 && p.text == p.slot.text {
			u.fail(pos, "another struct for a pointer that changes")
		}
		text = v.text
	case structForm:
		if v.form.kind != structForm || len(v.moves) != 0 || !u.h.same(v.form, p.form) || v.at != nil && v.form.linear() || v.form.linear() && root.shared {
			u.fail(pos, "another kind of struct for a variable")
		}
		text = v.text
	default:
		if p.form.layout != nil {
			if !v.null && !u.h.same(v.form, p.form) {
				u.fail(pos, "another kind of pointer for a variable")
			}
			text = v.text
		} else {
			if v.form.kind == stateForm && len(v.moves) != 0 {
				u.fail(pos, "struct that has two places")
			}
			text = u.plain(v, t, pos)
		}
	}
	if p.slot.alone && p.text != p.slot.text {
		u.wantStruct(p.slot, pos)
	}
	u.line("%s = %s", p.text, text)
	u.change(p, p.through, pos)
	if p.text == p.slot.text {
		delete(u.nonNil, p.slot)
		for _, w := range p.slot.views {
			if w.form.kind == listForm {
				u.fail(pos, "slice of an array that something keeps")
			}
		}
		u.settle(p.slot, v, pos)
	} else {
		u.settleAt(p, v, pos)
	}
}

// setListElement writes to an array that is a slice in the new code.
func (u *handedUnit) setListElement(list, at *handedPlace, value string, pos token.Pos) {
	if list.text == list.slot.text && list.slot.param < 0 {
		u.line("%s = %s", at.text, value)
		u.change(list, false, pos)
		return
	}
	if !u.isFresh(list) {
		u.fail(pos, "change of an array that a slice shares")
	}
	index := strings.TrimSuffix(strings.TrimPrefix(at.text, list.text+"["), "]")
	if _, err := strconv.Atoi(index); err != nil {
		index = u.temp(index)
	}
	t := u.h.text(list.form)
	u.line("%s = append(append(append(%s(nil), %s[:%s]...), %s), %s[%s+1:]...)", list.text, t, list.text, index, value, list.text, index)
	u.change(list, list.through, pos)
	for _, l := range u.loops {
		l.filled[list.text], l.replaced[list.text] = true, true
	}
}

// assignElement writes to an element of a slice or a map, or to what a pointer
// in another value leads to.
func (u *handedUnit) assignElement(e ast.Expr, v held, t types.Type) {
	pos := e.Pos()
	x, ok := ast.Unparen(e).(*ast.IndexExpr)
	if !ok {
		u.fail(pos, "write to something other than a variable")
	}
	base := u.placeOf(x.X)
	if base == nil || base.form.kind != plainForm {
		u.fail(pos, "write to an element of something other than a variable")
	}
	value := u.plain(v, t, pos)
	key := types.Type(types.Typ[types.Int])
	m, isMap := base.form.t.Underlying().(*types.Map)
	if isMap {
		key = m.Key()
	}
	index := u.value(x.Index, key)
	u.escape(v, pos)
	u.line("%s[%s] = %s", base.text, index, value)
	u.written(base, isMap, pos)
}

// written notes a write to an element of the slice or map at base.
func (u *handedUnit) written(base *handedPlace, isMap bool, pos token.Pos) {
	if isMap || base.text != base.slot.text {
		u.change(base, true, pos)
		return
	}
	if base.slot.param < 0 {
		u.touch(base.slot, true, pos)
		return
	}
	if !u.isAlone(base.text) {
		u.fail(pos, "write to a slice whose memory something else can share")
	}
	u.filledAt(base, pos)
	base.slot.written = true
}

// update writes x op= y.
func (u *handedUnit) update(e ast.Expr, op token.Token, y string, pos token.Pos) {
	p := u.placeOf(e)
	if p == nil {
		x, ok := ast.Unparen(e).(*ast.IndexExpr)
		if !ok {
			u.fail(pos, "write to something other than a variable")
		}
		base := u.placeOf(x.X)
		if base == nil || base.form.kind != plainForm {
			u.fail(pos, "write to an element of something other than a variable")
		}
		key := types.Type(types.Typ[types.Int])
		m, isMap := base.form.t.Underlying().(*types.Map)
		if isMap {
			key = m.Key()
		}
		u.line("%s[%s] %s %s", base.text, u.value(x.Index, key), op, y)
		u.written(base, isMap, pos)
		return
	}
	if p.slot.root().gone {
		u.fail(pos, "use of a struct that is a part of another one")
	}
	if p.slot.alone && p.text != p.slot.text {
		u.wantStruct(p.slot, pos)
	}
	if x, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
		if list := u.placeOf(x.X); list.form.kind == listForm && list.text != list.slot.text {
			u.fail(pos, "change of an element of an array in a struct")
		}
	}
	if p.form.kind != plainForm || p.form.layout != nil {
		u.fail(pos, "change of this kind of value")
	}
	u.line("%s %s %s", p.text, op, y)
	u.change(p, p.through, pos)
}

func (u *handedUnit) assignment(x *ast.AssignStmt) {
	if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
		y := u.glance(x.Rhs[0])
		if p := u.placeOf(x.Lhs[0]); p != nil {
			u.touch(p.slot, false, x.Pos())
		}
		u.accesses = nil
		u.update(x.Lhs[0], x.Tok, "("+y+")", x.Pos())
		return
	}
	set := func(i int, v held, t types.Type) {
		if id, ok := x.Lhs[i].(*ast.Ident); ok && x.Tok == token.DEFINE && (u.src.info.Defs[id] != nil || id.Name == "_") {
			if o := u.src.info.Defs[id]; o != nil {
				t = u.solid(o.Type())
			}
			u.define(id, v, t)
			return
		}
		if id, ok := ast.Unparen(x.Lhs[i]).(*ast.Ident); !ok || id.Name != "_" {
			t = u.typeOf(x.Lhs[i])
		}
		u.assign(x.Lhs[i], v, t)
	}
	if u.parallel(x) || u.ownAppend(x) {
		return
	}
	if len(x.Lhs) == len(x.Rhs) {
		values := make([]held, len(x.Rhs))
		for i, e := range x.Rhs {
			if call, ok := ast.Unparen(e).(*ast.CallExpr); ok && u.asksNil(x.Lhs[i]) {
				values[i] = u.call(call, 1)[0]
			} else {
				values[i] = u.peek(e)
			}
		}
		if len(x.Lhs) > 1 {
			// Go reads every right side before it writes.
			for i := range values {
				v := &values[i]
				if v.form.kind == plainForm && v.form.layout == nil && !v.null {
					t := u.typeOf(x.Rhs[i])
					if b, ok := t.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
						continue
					}
					name := u.h.name("t")
					u.line("var %s %s = %s", name, u.h.typeName(t), v.text)
					if v.at != nil {
						u.escape(*v, x.Pos())
					}
					*v = held{text: name, form: v.form, fresh: v.fresh, nonNil: v.nonNil, isNil: v.isNil, views: v.views}
				} else if v.form.kind != knownForm && !v.null {
					u.fail(x.Pos(), "several structs in one assignment")
				}
			}
		}
		u.accesses = nil
		for i, v := range values {
			set(i, v, u.typeOf(x.Rhs[i]))
		}
		return
	}
	var values []held
	var ts []types.Type
	switch e := ast.Unparen(x.Rhs[0]).(type) {
	case *ast.CallExpr:
		asks := 0
		for i := range x.Lhs {
			if u.asksNil(x.Lhs[i]) {
				asks |= 1 << i
			}
		}
		values = u.call(e, asks)
		for i, v := range values {
			if id, ok := x.Lhs[i].(*ast.Ident); ok && v.null && id.Name != "_" {
				u.madeNil = u.src.info.ObjectOf(id)
			}
		}
		if tuple, ok := u.typeOf(e).(*types.Tuple); ok {
			ts = tupleTypes(tuple)
		}
	case *ast.IndexExpr, *ast.TypeAssertExpr:
		t := u.typeOf(x.Lhs[0])
		if tuple, ok := u.src.info.TypeOf(e).(*types.Tuple); ok {
			t = u.solid(tuple.At(0).Type())
		}
		ts = []types.Type{t, types.Typ[types.Bool]}
		if a, ok := e.(*ast.TypeAssertExpr); ok {
			v := u.peek(a.X)
			if v.form.kind != plainForm || v.form.layout != nil {
				out, ok := u.assert(v, u.typeOf(a.Type))
				if !ok && v.form.hides && v.form.layout != nil && types.IsInterface(t) {
					u.out.resolvedAssertion = true
				}
				if !ok {
					out = held{text: "nil", form: plain(t), null: true}
					if !types.IsInterface(t) && !isPointerType(t) {
						u.fail(x.Pos(), "type assertion that always fails")
					}
				}
				values = []held{out, truth(ok)}
				break
			}
			u.escape(v, x.Pos())
			a, b := u.h.name("t"), u.h.name("t")
			u.line("%s, %s := %s.(%s)", a, b, v.text, u.h.typeName(t))
			values = []held{{text: a, form: plain(t)}, {text: b, form: plain(types.Typ[types.Bool])}}
			break
		}
		a, b := u.h.name("t"), u.h.name("t")
		v := u.index(e.(*ast.IndexExpr))
		u.line("%s, %s := %s", a, b, v.text)
		values = []held{{text: a, form: plain(t)}, {text: b, form: plain(types.Typ[types.Bool])}}
	}
	if len(values) != len(x.Lhs) || len(ts) != len(values) {
		u.fail(x.Pos(), "assignment of this kind")
	}
	u.accesses = nil
	for i, v := range values {
		set(i, v, ts[i])
		if u.guard != nil && u.guard.err == nil {
			// The error is the last result.
			if id, ok := x.Lhs[len(x.Lhs)-1].(*ast.Ident); ok && i < len(x.Lhs)-1 {
				u.guard.err = u.src.info.ObjectOf(id)
			}
		}
	}
}

// parallel writes an assignment to several simple variables, such as
// i, j = i+1, j-1.
func (u *handedUnit) parallel(x *ast.AssignStmt) bool {
	if x.Tok != token.ASSIGN || len(x.Lhs) < 2 || len(x.Lhs) != len(x.Rhs) {
		return false
	}
	var lhs, rhs []string
	for i := range x.Lhs {
		id, ok := ast.Unparen(x.Lhs[i]).(*ast.Ident)
		s := u.slots[u.src.info.Uses[id]]
		if !ok || s == nil || s.form.kind != plainForm || sharesMemory(s.form.t) {
			return false
		}
		lhs = append(lhs, s.text)
	}
	for i, e := range x.Rhs {
		ok := true
		ast.Inspect(e, func(n ast.Node) bool {
			if _, call := n.(*ast.CallExpr); call {
				ok = false
			}
			return ok
		})
		if !ok {
			return false
		}
		rhs = append(rhs, u.value(e, u.typeOf(x.Lhs[i])))
	}
	u.accesses = nil
	for _, e := range x.Lhs {
		u.change(u.placeOf(e), false, e.Pos())
	}
	u.line("%s = %s", strings.Join(lhs, ", "), strings.Join(rhs, ", "))
	return true
}

// asksNil reports whether the code compares the variable e with nil.
func (u *handedUnit) asksNil(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && u.nils[u.src.info.ObjectOf(id)]
}

func (u *handedUnit) declaration(d *ast.GenDecl) {
	switch d.Tok {
	case token.CONST:
		return
	case token.TYPE:
		u.fail(d.Pos(), "type inside a function")
	}
	for _, spec := range d.Specs {
		s := spec.(*ast.ValueSpec)
		if len(s.Values) != 0 {
			tok := &ast.AssignStmt{TokPos: s.Pos(), Tok: token.DEFINE, Rhs: s.Values}
			for _, id := range s.Names {
				tok.Lhs = append(tok.Lhs, id)
			}
			u.assignment(tok)
			continue
		}
		for _, id := range s.Names {
			o := u.src.info.Defs[id]
			if o == nil {
				continue
			}
			t := u.solid(o.Type())
			f := u.h.emptyForm(t, nil, id.Pos())
			if u.arrays[o] {
				f = form{kind: listForm, t: t}
			}
			v := u.declare(o, f, id.Name)
			u.line("var %s %s = %s", v.text, u.h.text(f), u.h.zero(f, id.Pos()))
			for _, path := range slicePaths(f, "", 0) {
				u.fresh[v.text+path] = true
			}
			if _, list := t.Underlying().(*types.Slice); list {
				u.fresh[v.text] = true
				if u.nils[o] {
					v.isNil = u.h.name("isNil")
					u.line("var %s bool = true", v.isNil)
				}
			}
		}
	}
}

func (u *handedUnit) returnStmt(x *ast.ReturnStmt) {
	n := u.fn.Signature().Results().Len()
	var values []held
	switch {
	case len(x.Results) == 0 && n != 0:
		for _, s := range u.named {
			if s.root().gone {
				u.fail(x.Pos(), "use of a struct that is a part of another one")
			}
			at := &handedPlace{slot: s, text: s.text, form: s.form}
			values = append(values, held{text: s.text, form: s.form, at: at, isNil: s.isNil, views: s.views, nonNil: u.nonNil[s]})
		}
	case len(x.Results) == 1 && n > 1:
		values = u.call(ast.Unparen(x.Results[0]).(*ast.CallExpr), u.asks)
	default:
		for i, e := range x.Results {
			if call, ok := ast.Unparen(e).(*ast.CallExpr); ok && u.asks&(1<<i) != 0 {
				values = append(values, u.call(call, 1)[0])
				continue
			}
			v := u.peek(e)
			if !v.null && types.IsInterface(u.solid(u.fn.Signature().Results().At(i).Type())) && v.form.kind == stateForm {
				v.nonNil = true
			}
			values = append(values, v)
		}
	}
	u.ret(values, x.Pos())
}

func (u *handedUnit) ifStmt(x *ast.IfStmt) bool {
	if x.Init != nil {
		u.line("{")
		u.depth++
		u.undo = append(u.undo, nil)
		u.awaitTest(x.Init, x)
		u.stmt(x.Init)
		u.accesses = nil
		if u.guard != nil {
			u.fail(x.Pos(), "change of a struct that a call returns, without a test of the error first")
		}
		u.knownNil, u.madeNil = u.madeNil, nil
		plain := *x // with the same body, see takeLate
		plain.Init = nil
		ended := u.ifStmt(&plain)
		u.leave(ended)
		u.line("}")
		return ended
	}
	c := u.peek(x.Cond)
	if c.form.truth != nil {
		if constant.BoolVal(c.form.truth) {
			return u.stmt(x.Body)
		}
		return u.stmt(x.Else)
	}
	onError, onDone := u.takeLate(x)
	if o := errorTest(u.src.info, x.Cond, false); o != nil && o == u.knownNil && onError+onDone == "" {
		return u.stmt(x.Else)
	}
	u.line("if %s {\n%s", c.text, onError)
	before := u.flow()
	var ends []flow
	if o := errorTest(u.src.info, x.Cond, false); o != nil && u.slots[o] != nil {
		u.nonNil[u.slots[o]] = true
	}
	u.accesses = nil
	first := u.block(x.Body.List)
	if !first {
		ends = append(ends, u.flow())
	}
	u.follow(before)
	second := false
	if x.Else != nil {
		u.line("} else {")
		if o := errorTest(u.src.info, x.Cond, true); o != nil && u.slots[o] != nil {
			u.nonNil[u.slots[o]] = true
		}
		u.accesses = nil
		if b, ok := x.Else.(*ast.BlockStmt); ok {
			second = u.block(b.List)
		} else {
			second = u.stmt(x.Else)
		}
	}
	u.line("}\n%s", onDone)
	if !second {
		ends = append(ends, u.flow())
	}
	u.follow(meet(ends))
	return first && second
}

// loop writes the body of a loop.
func (u *handedUnit) loop(label string, body func()) handedTarget {
	l := &handedLoop{filled: map[string]bool{}, killed: map[string]bool{}, replaced: map[string]bool{}}
	before := u.flow()
	u.loops = append(u.loops, l)
	u.targets = append(u.targets, handedTarget{label: label, loop: true, depth: len(u.undo)})
	u.nonNil = map[*handedSlot]bool{}
	body()
	t := u.targets[len(u.targets)-1]
	u.targets = u.targets[:len(u.targets)-1]
	u.loops = u.loops[:len(u.loops)-1]
	for text := range l.killed {
		if before.fresh[text] && l.filled[text] {
			u.fail(u.decl.Pos(), "loop that fills a slice and keeps it")
		}
		delete(before.fresh, text)
	}
	before.nonNil = nil
	u.follow(before)
	return t
}

func (u *handedUnit) forStmt(x *ast.ForStmt, label string) bool {
	u.line("{")
	u.depth++
	u.undo = append(u.undo, nil)
	u.stmt(x.Init)
	u.accesses = nil
	broken := false
	u.loop(label, func() {
		var cond held
		var post string
		lines := ""
		if x.Cond != nil {
			lines = u.aside(func() { cond = u.peek(x.Cond) })
			if cond.form.truth != nil {
				u.fail(x.Pos(), "loop with a known condition")
			}
			broken = true
		}
		u.accesses = nil
		body := u.aside(func() { u.block(x.Body.List) })
		u.accesses = nil
		post = strings.TrimSpace(u.aside(func() { u.stmt(x.Post) }))
		if strings.Contains(post, "\n") {
			u.fail(x.Post.Pos(), "loop whose last step changes several things")
		}
		if label != "" {
			u.line("%s:", label)
		}
		if lines == "" {
			u.line("for ; %s; %s {\n%s}", cond.text, post, body)
		} else {
			u.line("for ; ; %s {\n%sif !(%s) {\nbreak\n}\n%s}", post, lines, cond.text, body)
		}
		broken = broken || len(u.targets[len(u.targets)-1].left) != 0
	})
	u.leave(false)
	u.line("}")
	return !broken
}

func (u *handedUnit) rangeStmt(x *ast.RangeStmt, label string) {
	v := u.peek(x.X)
	if v.form.kind != plainForm && v.form.kind != listForm || v.form.layout != nil || isPointerType(v.form.t) {
		u.fail(x.Pos(), "loop over this value")
	}
	switch v.form.t.Underlying().(type) {
	case *types.Signature, *types.Chan:
		u.fail(x.Pos(), "loop over a function or a channel")
	}
	if v.form.kind != listForm && isArrayType(v.form.t) && v.at != nil && x.Value != nil {
		v.text = u.temp(v.text)
	}
	var elem types.Type
	if x.Value != nil {
		elem = u.typeOf(x.Value)
		if id, ok := x.Value.(*ast.Ident); ok && x.Tok == token.DEFINE && u.src.info.Defs[id] != nil {
			elem = u.solid(u.src.info.Defs[id].Type())
		}
		if elem != nil && sharesMemory(elem) {
			u.escape(v, x.Pos())
		}
	}
	u.accesses = nil
	u.loop(label, func() {
		names := []string{"_", "_"}
		body := u.aside(func() {
			u.depth++
			u.undo = append(u.undo, nil)
			for i, e := range []ast.Expr{x.Key, x.Value} {
				id, isIdent := e.(*ast.Ident)
				if e == nil || isIdent && id.Name == "_" {
					continue
				}
				if x.Tok == token.DEFINE {
					o := u.src.info.Defs[id]
					t := u.solid(o.Type())
					s := u.declare(o, plain(t), id.Name)
					names[i] = s.text
					if u.arrays[o] {
						u.fail(e.Pos(), "slice of an array in a loop")
					}
					continue
				}
				names[i] = u.h.name("t")
				u.assign(e, held{text: names[i], form: plain(u.typeOf(e))}, u.typeOf(e))
			}
			u.leave(u.block(x.Body.List))
		})
		if label != "" {
			u.line("%s:", label)
		}
		text := v.text
		if v.literal {
			text = "(" + text + ")"
		}
		switch {
		case x.Key == nil:
			u.line("for range %s {\n%s}", text, body)
		case x.Value == nil:
			u.line("for %s := range %s {\n%s}", names[0], text, body)
		default:
			u.line("for %s, %s := range %s {\n%s}", names[0], names[1], text, body)
		}
		if l := u.loops[len(u.loops)-1]; v.at != nil && l.replaced[v.at.text] && x.Value != nil {
			u.fail(x.Pos(), "loop over a slice that it fills")
		}
		if v.at != nil && v.form.kind == listForm && x.Value != nil && u.assignsElement(x.Body, v.at.slot.obj) {
			u.fail(x.Pos(), "loop over an array that it changes")
		}
	})
}

// assignsElement reports whether a block may write to an element of o.
func (u *handedUnit) assignsElement(body ast.Node, o types.Object) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		x, ok := n.(*ast.IndexExpr)
		if ok {
			if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && u.src.info.Uses[id] == o {
				found = true
			}
		}
		return !found
	})
	return found
}

func (u *handedUnit) switchStmt(x *ast.SwitchStmt, label string) bool {
	u.line("{")
	u.depth++
	u.undo = append(u.undo, nil)
	u.stmt(x.Init)
	u.accesses = nil
	tag := ""
	if x.Tag != nil {
		tag = u.temp(u.glance(x.Tag))
	}
	u.accesses = nil
	ended := u.clauses(x.Body.List, label, "switch "+tag+" {", func(c *ast.CaseClause) string {
		var texts []string
		for _, e := range c.List {
			var v held
			if u.aside(func() { v = u.peek(e) }) != "" {
				u.fail(e.Pos(), "case that changes something")
			}
			texts = append(texts, u.plain(v, u.typeOf(e), e.Pos()))
		}
		return strings.Join(texts, ", ")
	}, nil)
	u.leave(ended)
	u.line("}")
	return ended
}

func (u *handedUnit) clauses(list []ast.Stmt, label, head string, conds func(*ast.CaseClause) string, enter func(*ast.CaseClause)) bool {
	if label != "" {
		u.line("%s:", label)
	}
	u.line("%s", head)
	before := u.flow()
	u.targets = append(u.targets, handedTarget{label: label, depth: len(u.undo)})
	var ends []flow
	all, hasDefault, through := true, false, false
	for _, s := range list {
		c := s.(*ast.CaseClause)
		u.follow(before)
		if through {
			u.follow(flow{}) // The clause before can lead here.
		}
		if c.List == nil {
			hasDefault = true
			u.line("default:")
		} else {
			u.line("case %s:", conds(c))
		}
		u.accesses = nil
		if enter != nil {
			enter(c)
		}
		ended := u.block(c.Body)
		through = false
		if n := len(c.Body); n != 0 {
			if b, ok := c.Body[n-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				through = true
			}
		}
		if !ended && !through {
			ends = append(ends, u.flow())
			all = false
		}
	}
	u.line("}")
	t := u.targets[len(u.targets)-1]
	u.targets = u.targets[:len(u.targets)-1]
	for _, f := range t.left {
		ends = append(ends, f)
		all = false
	}
	if !hasDefault {
		ends = append(ends, before)
		all = false
	}
	u.follow(meet(ends))
	return all
}

func (u *handedUnit) typeSwitch(x *ast.TypeSwitchStmt, label string) bool {
	var subject ast.Expr
	var name *ast.Ident
	switch a := x.Assign.(type) {
	case *ast.ExprStmt:
		subject = ast.Unparen(a.X).(*ast.TypeAssertExpr).X
	case *ast.AssignStmt:
		name = a.Lhs[0].(*ast.Ident)
		subject = ast.Unparen(a.Rhs[0]).(*ast.TypeAssertExpr).X
	}
	u.line("{")
	u.depth++
	u.undo = append(u.undo, nil)
	u.stmt(x.Init)
	u.accesses = nil
	v := u.peek(subject)
	ended := false
	if v.form.kind != plainForm || v.form.layout != nil {
		var chosen *ast.CaseClause
		found := false
		for _, s := range x.Body.List {
			c := s.(*ast.CaseClause)
			if c.List == nil && !found {
				chosen = c
			}
			for _, e := range c.List {
				if u.src.info.Types[e].IsNil() || found {
					continue
				}
				if _, ok := u.assert(v, u.typeOf(e)); ok {
					chosen, found = c, true
				}
			}
		}
		if chosen != nil {
			ended = u.clauses([]ast.Stmt{&ast.CaseClause{Case: chosen.Case, Body: chosen.Body}}, label, "switch {", nil, func(*ast.CaseClause) {
				if name == nil {
					return
				}
				if o := u.src.info.Implicits[chosen]; o != nil && v.at != nil && v.form.kind != knownForm {
					u.slots[o] = &handedSlot{obj: o, param: -1, form: v.form, text: v.at.text, home: v.at.slot, shared: true}
					v.at.slot.root().shared = true
				} else if o != nil && v.form.kind == knownForm {
					u.slots[o] = &handedSlot{obj: o, param: -1, form: v.form}
				} else if o != nil {
					u.fail(x.Pos(), "type switch of a new value")
				}
			})
		}
	} else {
		u.escape(v, x.Pos())
		variable := ""
		if name != nil {
			variable = u.h.name(name.Name)
		}
		head := "switch " + v.text + ".(type) {"
		if name != nil {
			head = "switch " + variable + " := " + v.text + ".(type) {"
		}
		ended = u.clauses(x.Body.List, label, head, func(c *ast.CaseClause) string {
			var texts []string
			for _, e := range c.List {
				if u.src.info.Types[e].IsNil() {
					texts = append(texts, "nil")
				} else {
					texts = append(texts, u.h.typeName(u.typeOf(e)))
				}
			}
			return strings.Join(texts, ", ")
		}, func(c *ast.CaseClause) {
			if o := u.src.info.Implicits[c]; o != nil {
				u.slots[o] = &handedSlot{obj: o, param: -1, form: plain(u.solid(o.Type())), text: variable}
			}
		})
	}
	u.leave(ended)
	u.line("}")
	return ended
}
