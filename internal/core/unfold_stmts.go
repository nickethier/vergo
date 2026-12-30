package core

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"slices"
	"strings"
)

func (u *unfolder) block(f *foldFrame, list []ast.Stmt) {
	for _, s := range list {
		if u.st.dead {
			return
		}
		u.stmt(f, s, nil)
	}
}

// stmt runs one statement. label is its label, or nil.
func (u *unfolder) stmt(f *foldFrame, s ast.Stmt, label types.Object) {
	pos := s.Pos()
	switch x := s.(type) {
	case *ast.EmptyStmt:
	case *ast.BlockStmt:
		u.block(f, x.List)
	case *ast.LabeledStmt:
		u.stmt(f, x.Stmt, f.info.Defs[x.Label])
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(x.X).(*ast.CallExpr); ok {
			u.call(f, c)
			return
		}
		u.fail(pos, "a statement that Vergo does not follow")
	case *ast.DeclStmt:
		if d, ok := x.Decl.(*ast.GenDecl); ok && d.Tok == token.VAR {
			for _, spec := range d.Specs {
				u.declares(f, spec.(*ast.ValueSpec))
			}
		}
	case *ast.AssignStmt:
		u.assignment(f, x)
	case *ast.IncDecStmt:
		p := u.place(f, x.X)
		op := token.ADD
		if x.Tok == token.DEC {
			op = token.SUB
		}
		v := u.read(p, pos)
		u.store(p, u.arithmetic(op, v, u.constantValue(v.t, constant.MakeInt64(1), pos), v.t, pos), pos)
	case *ast.IfStmt:
		if x.Init != nil {
			u.stmt(f, x.Init, nil)
		}
		if u.st.dead {
			return
		}
		u.branch(x.If, u.eval(f, x.Cond), u.leaves(f, x), func() { u.block(f, x.Body.List) }, func() {
			if x.Else != nil {
				u.stmt(f, x.Else, nil)
			}
		})
	case *ast.SwitchStmt:
		u.switches(f, x, label)
	case *ast.TypeSwitchStmt:
		u.typeSwitch(f, x, label)
	case *ast.ForStmt:
		u.forLoop(f, x, label)
	case *ast.RangeStmt:
		u.rangeLoop(f, x, label)
	case *ast.BranchStmt:
		u.jump(f, x)
	case *ast.ReturnStmt:
		u.returnStmt(f, x)
	case *ast.DeferStmt:
		if u.inLoop != f.loops() {
			u.fail(pos, "defer in a loop")
		}
		fun, args := u.callee(f, x.Call)
		u.check(pos, append([]*foldValue{fun, fun.recv}, args...)...)
		if u.recovers(fun) {
			u.fail(pos, "a deferred call that can recover from a panic")
		}
		for i, a := range args {
			args[i] = u.settle(a, pos)
		}
		u.st.defers[f] = append(slices.Clip(u.st.defers[f]), &foldDefer{x.Call, u.settle(fun, pos), args})
	default:
		u.fail(pos, "a statement that Vergo does not follow")
	}
}

func (f *foldFrame) loops() int {
	if f.region == nil {
		return 0
	}
	return f.region.loops
}

// leaves reports whether code under n can jump out of a region that is split.
func (u *unfolder) leaves(f *foldFrame, n ast.Node) bool {
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			found = found || u.isSplit(f.region)
		case *ast.BranchStmt:
			for _, j := range f.jumps {
				found = found || u.isSplit(j.target) || u.isSplit(j.again)
			}
		}
		return !found
	})
	return found
}

func (u *unfolder) declare(f *foldFrame, id *ast.Ident, v *foldValue) {
	if id.Name == "_" {
		return
	}
	o := f.info.Defs[id]
	c := u.newCell(f.typ(o.Type(), id.Pos()), id.Name)
	u.assign(c, v, id.Pos())
	f.vars[o] = c
}

func (u *unfolder) declares(f *foldFrame, s *ast.ValueSpec) {
	var vs []*foldValue
	for _, e := range s.Values {
		vs = append(vs, u.evalAll(f, e)...)
	}
	u.check(s.Pos(), vs...)
	if len(vs) > 1 {
		for i, v := range vs {
			vs[i] = u.settle(v, s.Pos())
		}
	}
	for i, id := range s.Names {
		if u.st.dead {
			return
		}
		if len(vs) == 0 {
			if id.Name != "_" {
				u.declare(f, id, u.zero(f.typ(f.info.Defs[id].Type(), id.Pos()), id.Pos()))
			}
			continue
		}
		u.declare(f, id, vs[i])
	}
}

func (u *unfolder) assignment(f *foldFrame, x *ast.AssignStmt) {
	pos := x.Pos()
	if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
		p := u.place(f, x.Lhs[0])
		a := u.read(p, pos)
		b := u.eval(f, x.Rhs[0])
		u.check(pos, a, &foldValue{from: p.from})
		op := x.Tok - token.ADD_ASSIGN + token.ADD
		if op != token.SHL && op != token.SHR {
			b = u.convert(b, a.t, pos)
		}
		u.store(p, u.arithmetic(op, a, b, a.t, pos), pos)
		return
	}
	places := make([]*foldPlace, len(x.Lhs))
	for i, e := range x.Lhs {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if ok && (id.Name == "_" || x.Tok == token.DEFINE && f.info.Defs[id] != nil) {
			continue
		}
		p := u.place(f, e)
		places[i] = &p
	}
	var vs []*foldValue
	if len(x.Lhs) == 2 && len(x.Rhs) == 1 {
		vs = u.commaOk(f, x.Rhs[0])
	}
	if vs == nil {
		for _, e := range x.Rhs {
			vs = append(vs, u.evalAll(f, e)...)
		}
	}
	if u.st.dead {
		return
	}
	u.check(pos, vs...)
	for _, p := range places {
		if p != nil && p.code != nil {
			u.check(pos, p.code)
		}
		if p != nil {
			u.check(pos, &foldValue{from: p.from})
		}
	}
	if len(vs) != len(x.Lhs) {
		u.fail(pos, "an assignment that Vergo does not follow")
	}
	if len(vs) > 1 {
		written := 0
		for i, v := range vs {
			vs[i] = u.settle(v, pos)
			if places[i] != nil && places[i].code != nil {
				written++
			}
		}
		if written != 0 && len(vs) > 1 && slices.ContainsFunc(places, func(p *foldPlace) bool { return p != nil && p.cell != nil }) {
			// An index on the left side has its value before the assignment.
			for _, p := range places {
				if p != nil && p.code != nil && len(p.code.from) != 0 {
					u.fail(pos, "an assignment to an element and to a variable")
				}
			}
		}
	}
	if len(places) > 1 && slices.ContainsFunc(places, func(p *foldPlace) bool { return p != nil && p.code != nil && u.throughPackage(p.code.code) }) {
		u.fail(pos, "an assignment to an element of a package variable and to another variable")
	}
	for i, e := range x.Lhs {
		if places[i] == nil {
			if id := ast.Unparen(e).(*ast.Ident); id.Name != "_" {
				u.declare(f, id, vs[i])
			}
			continue
		}
		if places[i].cell == nil && i > 0 {
			places[i].code.heap = u.heap + 1 // The earlier ones only wrote.
		}
		u.store(*places[i], vs[i], pos)
	}
}

// throughPackage reports whether code reads a package variable to find a place.
// Another assignment of the same statement can change that variable first.
func (u *unfolder) throughPackage(code foldCode) bool {
	for i, b := range code {
		if b.v != "" && u.names.scope[b.v] != nil && (i != 0 || slices.ContainsFunc(code, func(b foldBit) bool { return strings.Contains(b.s, "[") })) {
			return true
		}
	}
	return false
}

// commaOk evaluates an expression with two values, or returns nil.
func (u *unfolder) commaOk(f *foldFrame, e ast.Expr) []*foldValue {
	switch x := ast.Unparen(e).(type) {
	case *ast.TypeAssertExpr:
		v, ok := u.assertType(f, x, true)
		return []*foldValue{v, ok}
	case *ast.IndexExpr:
		if _, ok := f.typeOf(x.X).Underlying().(*types.Map); !ok {
			return nil
		}
		p := u.indexPlace(f, x)
		a, b := u.fresh("t"), u.fresh("ok")
		u.fixed[a], u.fixed[b] = true, true
		u.emit(&foldNode{op: foldSet, to: []string{a, b}, types: []types.Type{p.code.t, types.Typ[types.Bool]}, code: p.code.code, pure: p.entry})
		return []*foldValue{plainValue(p.code.t, foldCode{{v: a}}), plainValue(types.Typ[types.Bool], foldCode{{v: b}})}
	}
	return nil
}

func (u *unfolder) resultCells(f *foldFrame, pos token.Pos) {
	for v := range f.sig.Results().Variables() {
		t := f.typ(v.Type(), pos)
		c := u.newCell(t, cmp.Or(v.Name(), "result"))
		u.assign(c, u.zero(t, pos), pos)
		f.vars[v] = c
		f.results = append(f.results, c)
	}
}

func (u *unfolder) returnStmt(f *foldFrame, x *ast.ReturnStmt) {
	if len(x.Results) != 0 {
		var vs []*foldValue
		for _, e := range x.Results {
			vs = append(vs, u.evalAll(f, e)...)
		}
		if u.st.dead {
			return
		}
		u.check(x.Pos(), vs...)
		if len(vs) > 1 {
			for i, v := range vs {
				vs[i] = u.settle(u.convert(v, f.results[i].t, x.Pos()), x.Pos())
			}
		}
		for i, c := range f.results {
			u.assign(c, vs[i], x.Pos())
		}
	}
	u.returns(f, x.Pos())
}

// returns runs the deferred calls and leaves the function.
func (u *unfolder) returns(f *foldFrame, pos token.Pos) {
	for {
		d := u.st.defers[f]
		if len(d) == 0 || u.st.dead {
			break
		}
		last := d[len(d)-1]
		u.st.defers[f] = d[:len(d)-1]
		u.apply(f, last.call, last.fun, last.args)
	}
	if u.st.dead {
		return
	}
	if f.region != nil {
		u.leave(f.region)
		return
	}
	code := codeOf("return ")
	for i, c := range f.results {
		if i != 0 {
			code = append(code, foldBit{s: ", "})
		}
		code = append(code, u.code(u.load(c, pos), pos)...)
	}
	u.emit(&foldNode{op: foldRun, code: code, ends: true})
	u.st.dead = true
}

func (u *unfolder) jump(f *foldFrame, x *ast.BranchStmt) {
	if x.Tok != token.BREAK && x.Tok != token.CONTINUE {
		u.fail(x.Pos(), "a jump that Vergo does not follow: "+x.Tok.String())
	}
	for _, j := range slices.Backward(f.jumps) {
		if x.Label != nil && f.info.Uses[x.Label] != j.label || x.Tok == token.CONTINUE && j.next == nil {
			continue
		}
		if x.Tok == token.BREAK {
			j.end()
		} else {
			j.next()
		}
		return
	}
	u.fail(x.Pos(), "a jump that Vergo does not follow")
}

// within runs code in which break and continue mean something else.
func (f *foldFrame) within(j foldJump, run func()) {
	f.jumps = append(f.jumps, j)
	defer func() { f.jumps = f.jumps[:len(f.jumps)-1] }()
	run()
}

func (u *unfolder) switches(f *foldFrame, x *ast.SwitchStmt, label types.Object) {
	u.labelled(x.Switch, func(r *foldRegion) {
		if x.Init != nil {
			u.stmt(f, x.Init, nil)
		}
		tag := u.truth(true)
		if x.Tag != nil {
			tag = u.settle(u.eval(f, x.Tag), x.Pos())
		}
		f.within(foldJump{label: label, end: func() { u.leave(r) }, target: r}, func() {
			u.cases(f, x.Body.List, 0, func(e ast.Expr) *foldValue {
				v := u.eval(f, e)
				if x.Tag == nil {
					return v
				}
				return u.equal(tag, v, e.Pos())
			})
		})
	})
}

// cases runs the clauses of a switch from number i on.
func (u *unfolder) cases(f *foldFrame, list []ast.Stmt, i int, matches func(ast.Expr) *foldValue) {
	if u.st.dead {
		return
	}
	if i == len(list) {
		for _, s := range list {
			if c := s.(*ast.CaseClause); c.List == nil {
				u.block(f, c.Body)
			}
		}
		return
	}
	c := list[i].(*ast.CaseClause)
	if len(c.Body) != 0 {
		if b, ok := c.Body[len(c.Body)-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
			u.fail(b.Pos(), "fallthrough")
		}
	}
	rest := func() { u.cases(f, list, i+1, matches) }
	if c.List == nil {
		rest()
		return
	}
	out := slices.ContainsFunc(list[i:], func(s ast.Stmt) bool { return u.leaves(f, s) })
	var next func(int)
	next = func(n int) {
		if n == len(c.List) || u.st.dead {
			rest()
			return
		}
		v := matches(c.List[n])
		// Several texts for one body are one condition, if they need no code.
		u.branch(c.List[n].Pos(), v, out, func() { u.block(f, c.Body) }, func() { next(n + 1) })
	}
	if v := u.anyOf(c.List, matches); v != nil {
		u.branch(c.Pos(), v, out, func() { u.block(f, c.Body) }, rest)
		return
	}
	next(0)
}

// anyOf joins conditions that need no code of their own, or returns nil.
func (u *unfolder) anyOf(list []ast.Expr, matches func(ast.Expr) *foldValue) *foldValue {
	if len(list) == 1 {
		return matches(list[0])
	}
	out, st, seq, heap := u.out, u.st.clone(), u.seq, u.heap
	var nodes []*foldNode
	u.out = &nodes
	pos := u.path.pos
	var all []*foldValue
	code := codeOf("(")
	for _, e := range list {
		v := matches(e)
		if v.truth != nil || len(nodes) != 0 || u.path.pos != pos || u.st.dead || v.kind != codeVal {
			u.out, u.st, u.seq, u.heap = out, st, seq, heap
			if u.path.pos != pos {
				u.fail(e.Pos(), "a case with branches of its own")
			}
			return nil
		}
		if len(all) != 0 {
			code = append(code, foldBit{s: " || "})
		}
		all, code = append(all, v), append(code, v.code...)
	}
	u.out = out
	return combined(types.Typ[types.Bool], append(code, foldBit{s: ")"}), all...)
}

func (u *unfolder) typeSwitch(f *foldFrame, x *ast.TypeSwitchStmt, label types.Object) {
	u.labelled(x.Switch, func(r *foldRegion) {
		if x.Init != nil {
			u.stmt(f, x.Init, nil)
		}
		var subject ast.Expr
		named := false
		switch s := x.Assign.(type) {
		case *ast.ExprStmt:
			subject = ast.Unparen(s.X).(*ast.TypeAssertExpr).X
		case *ast.AssignStmt:
			subject, named = ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr).X, true
		}
		v := u.settle(u.eval(f, subject), x.Pos())
		f.within(foldJump{label: label, end: func() { u.leave(r) }, target: r}, func() { u.typeCases(f, x.Body.List, 0, v, named) })
	})
}

func (u *unfolder) typeCases(f *foldFrame, list []ast.Stmt, i int, v *foldValue, named bool) {
	if u.st.dead {
		return
	}
	run := func(c *ast.CaseClause, v *foldValue) {
		if named {
			if o := f.info.Implicits[c]; o != nil {
				cell := u.newCell(f.typ(o.Type(), c.Pos()), o.Name())
				u.assign(cell, v, c.Pos())
				f.vars[o] = cell
			}
		}
		u.block(f, c.Body)
	}
	if i == len(list) {
		for _, s := range list {
			if c := s.(*ast.CaseClause); c.List == nil {
				run(c, v)
			}
		}
		return
	}
	c := list[i].(*ast.CaseClause)
	rest := func() { u.typeCases(f, list, i+1, v, named) }
	if c.List == nil {
		rest()
		return
	}
	out := slices.ContainsFunc(list[i:], func(s ast.Stmt) bool { return u.leaves(f, s) })
	var next func(int)
	next = func(n int) {
		if n == len(c.List) || u.st.dead {
			rest()
			return
		}
		found, value := (*foldValue)(nil), v
		if f.info.Types[c.List[n]].IsNil() {
			found = u.equal(v, &foldValue{kind: nilVal, t: v.t}, c.Pos())
		} else {
			value, found = u.asserted(v, f.typeOf(c.List[n]), true, c.Pos())
			if len(c.List) > 1 {
				value = v
			}
		}
		u.branch(c.List[n].Pos(), found, out, func() { run(c, value) }, func() { next(n + 1) })
	}
	next(0)
}

func (u *unfolder) forLoop(f *foldFrame, x *ast.ForStmt, label types.Object) {
	if x.Init != nil {
		if a, ok := x.Init.(*ast.AssignStmt); ok && a.Tok == token.DEFINE {
			for _, e := range a.Lhs {
				// Go has a new variable for each pass, and this has one for all.
				if o := f.info.Defs[e.(*ast.Ident)]; o != nil && (f.uses.shared[o] || f.uses.captured[o]) {
					u.fail(e.Pos(), "a loop variable that a function or a pointer uses")
				}
			}
		}
		u.stmt(f, x.Init, nil)
	}
	var cond func() *foldValue
	if x.Cond != nil {
		cond = func() *foldValue { return u.eval(f, x.Cond) }
	}
	u.loop(f, x.For, label, nil, nil, cond, func() { u.block(f, x.Body.List) }, func() {
		if x.Post != nil {
			u.stmt(f, x.Post, nil)
		}
	})
}

// loop writes a loop. header is what follows for, if that is a range, and keys are
// the variables that it sets.
func (u *unfolder) loop(f *foldFrame, pos token.Pos, label types.Object, header foldCode, keys []string, cond func() *foldValue, body, post func()) {
	if u.st.dead {
		return
	}
	outer := u.region
	outer.count[pos]++
	id := fmt.Sprintf("%s/l%d.%d", outer.id, pos, outer.count[pos])
	start, out, seq := u.st, u.out, u.seq
	name := u.fresh("loop")
	for range 40 {
		u.seq = seq + 1
		var ends, backs []*foldState
		n := &foldNode{op: foldLoop, code: header, to: keys, label: name}
		if header != nil {
			ends = append(ends, start.clone())
		}
		u.st = start.clone()
		u.inLoop++
		n.body = u.explore(func() {
			u.region = &foldRegion{id: id, boundary: true, count: map[token.Pos]int{}, loops: u.inLoop}
			end := func() {
				if u.st.dead {
					return
				}
				u.emit(&foldNode{op: foldBreak, label: name})
				ends = append(ends, u.st.clone())
				u.st.dead = true
			}
			if cond != nil {
				c := cond()
				if !u.st.dead && (c.truth == nil || !constant.BoolVal(c.truth)) {
					if c.truth != nil {
						end()
						return
					}
					stop := &foldNode{op: foldIf, stop: u.code(c, pos), code: negated(u.code(c, pos)), body: []*foldNode{{op: foldBreak, label: name}}}
					u.emit(stop)
					ends = append(ends, u.st.clone())
				}
			}
			u.labelled(pos, func(r *foldRegion) {
				f.within(foldJump{label: label, end: end, next: func() { u.leave(r) }, again: r}, body)
			})
			if !u.st.dead {
				post()
			}
			if !u.st.dead {
				backs = append(backs, u.st.clone())
			}
		})
		u.inLoop--
		u.out = out
		next := u.widen(start, backs)
		if sameState(next, start) {
			alive := start.clone()
			alive.dead = false
			u.st = alive
			u.emit(n)
			if len(ends) == 0 {
				u.st.dead = true
				return
			}
			u.st = u.merge(ends, nil)
			return
		}
		start = next
	}
	u.fail(pos, "a loop that Vergo does not follow")
}

// widen forgets what one pass of a loop changes.
func (u *unfolder) widen(start *foldState, backs []*foldState) *foldState {
	out := start.clone()
	for _, s := range backs {
		for c := range start.vals {
			if w := s.vals[c]; w != nil {
				out.vals[c] = u.meet(c, out.vals[c], w, nil)
			}
		}
	}
	return out
}

func sameState(a, b *foldState) bool {
	for c, v := range a.vals {
		if w := b.vals[c]; v != w && (v.kind != lostVal || w.kind != lostVal) && !same(v, w) {
			return false
		}
	}
	return true
}

// oneVariable reports whether the code at pos is of a Go version in which all
// passes of a loop share its variables.
func (f *foldFrame) oneVariable(pos token.Pos) bool {
	v := f.pkg.GoVersion()
	for file, own := range f.info.FileVersions {
		if file.FileStart <= pos && pos < file.FileEnd {
			v = own
		}
	}
	return version.IsValid(v) && version.Compare(v, "go1.22") < 0
}

func (u *unfolder) rangeLoop(f *foldFrame, x *ast.RangeStmt, label types.Object) {
	pos := x.For
	for _, e := range []ast.Expr{x.Key, x.Value} {
		if id, ok := e.(*ast.Ident); ok && x.Tok == token.DEFINE && f.oneVariable(pos) {
			if o := f.info.Defs[id]; o != nil && (f.uses.shared[o] || f.uses.captured[o]) {
				u.fail(pos, "a loop variable that a function or a pointer uses")
			}
		}
	}
	over := u.settle(u.eval(f, x.X), pos)
	if u.st.dead {
		return
	}
	if over.kind == nilVal {
		switch over.t.Underlying().(type) {
		case *types.Pointer:
			u.fail(pos, "a loop over a nil pointer")
		case *types.Signature:
			u.panics()
		}
		return
	}
	if over.kind == listVal {
		u.unroll(f, x, over, label)
		return
	}
	t := over.t
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	var kinds [2]types.Type
	switch c := t.Underlying().(type) {
	case *types.Slice:
		kinds = [2]types.Type{types.Typ[types.Int], c.Elem()}
	case *types.Array:
		kinds = [2]types.Type{types.Typ[types.Int], c.Elem()}
	case *types.Map:
		kinds = [2]types.Type{c.Key(), c.Elem()}
	case *types.Basic:
		if c.Info()&types.IsString != 0 {
			kinds = [2]types.Type{types.Typ[types.Int], types.Typ[types.Rune]}
		} else {
			kinds[0] = over.t
		}
	default:
		u.fail(pos, "a loop that Vergo does not follow")
	}
	var keys []string
	var sets []func()
	for i, e := range []ast.Expr{x.Key, x.Value} {
		if e == nil {
			continue
		}
		id, ok := ast.Unparen(e).(*ast.Ident)
		if ok && id.Name == "_" {
			keys = append(keys, "_")
			continue
		}
		if x.Tok != token.DEFINE {
			if !ok {
				u.fail(e.Pos(), "a loop that writes to memory")
			}
			name := u.fresh("each")
			u.fixed[name] = true
			keys = append(keys, name)
			sets = append(sets, func() { u.store(u.place(f, e), plainValue(kinds[i], foldCode{{v: name}}), pos) })
			continue
		}
		o := f.info.Defs[id]
		name := u.fresh(id.Name)
		keys = append(keys, name)
		if !u.splits(f.typ(o.Type(), id.Pos())) && f.uses.assigned[o] == 1 && !f.uses.shared[o] {
			u.fixed[name] = true
			c := &foldCell{name: name, t: f.typ(o.Type(), id.Pos())}
			sets = append(sets, func() {
				u.st.vals[c] = u.self(c)
				f.vars[o] = c
			})
			continue
		}
		u.fixed[name] = true
		sets = append(sets, func() { u.declare(f, id, plainValue(f.typ(o.Type(), id.Pos()), foldCode{{v: name}})) })
	}
	for len(keys) != 0 && keys[len(keys)-1] == "_" {
		keys = keys[:len(keys)-1]
	}
	u.loop(f, pos, label, joined("range ", u.code(over, pos)), keys, nil, func() {
		for _, set := range sets {
			set()
		}
		u.block(f, x.Body.List)
	}, func() {})
}

// unroll writes the body of a loop once for each element of a known list.
func (u *unfolder) unroll(f *foldFrame, x *ast.RangeStmt, list *foldValue, label types.Object) {
	u.labelled(x.For, func(all *foldRegion) {
		for i, v := range list.elems {
			if u.st.dead {
				return
			}
			u.labelled(x.For, func(pass *foldRegion) {
				for n, e := range []ast.Expr{x.Key, x.Value} {
					if e == nil {
						continue
					}
					value := v
					if n == 0 {
						value = u.constantValue(types.Typ[types.Int], constant.MakeInt64(int64(i)), x.For)
					}
					if id, ok := ast.Unparen(e).(*ast.Ident); ok && (id.Name == "_" || x.Tok == token.DEFINE) {
						u.declare(f, id, value)
						continue
					}
					if _, ok := ast.Unparen(e).(*ast.Ident); !ok {
						u.fail(e.Pos(), "a loop that writes to memory") // Go finds both places first.
					}
					u.store(u.place(f, e), value, x.For)
				}
				f.within(foldJump{label: label, end: func() { u.leave(all) }, next: func() { u.leave(pass) }, target: all, again: pass}, func() { u.block(f, x.Body.List) })
			})
		}
	})
}
