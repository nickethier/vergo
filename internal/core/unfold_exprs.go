package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// foldClosure is a function literal with the variables around it.
type foldClosure struct {
	lit   *ast.FuncLit
	frame *foldFrame
}

// foldPlace is what can be on the left side of an assignment.
type foldPlace struct {
	cell  *foldCell  // or
	code  *foldValue // a place in memory that several names can lead to
	entry bool       // of a map, so a read cannot panic
	copy  bool       // The cell is a copy of an element of a list.
	from  []foldRead // the pointers that lead to the cell
}

// with adds reads to a value, see check.
func (v *foldValue) with(from []foldRead) *foldValue {
	if len(from) == 0 {
		return v
	}
	c := *v
	c.from = append(slices.Clip(c.from), from...)
	return &c
}

func (f *foldFrame) typeOf(e ast.Expr) types.Type { return f.typ(f.info.TypeOf(e), e.Pos()) }

// typ puts the type arguments of a generic function into a type of its code.
func (f *foldFrame) typ(t types.Type, pos token.Pos) types.Type {
	if len(f.types) == 0 || t == nil {
		return t
	}
	out := substitute(t, f.types)
	if out == nil || hasLocalType(out, 0) {
		panic(foldError{pos, "a type that depends on a type parameter: " + t.String()})
	}
	return out
}

func (f *foldFrame) cell(o types.Object) *foldCell {
	for ; f != nil; f = f.around {
		if c := f.vars[o]; c != nil {
			return c
		}
	}
	return nil
}

// eval runs the code of e and returns its value.
func (u *unfolder) eval(f *foldFrame, e ast.Expr) *foldValue {
	vs := u.evalAll(f, e)
	if len(vs) != 1 {
		u.fail(e.Pos(), "an expression without one value")
	}
	return vs[0]
}

// hasLocalType reports whether t uses a type that a function declares. In a generic
// function, that is another type for each instance.
func hasLocalType(t types.Type, depth int) bool {
	if depth > 6 {
		return true
	}
	within := func(t types.Type) bool { return hasLocalType(t, depth+1) }
	switch x := types.Unalias(t).(type) {
	case *types.Named:
		o := x.Obj()
		return o.Pkg() != nil && o.Parent() != o.Pkg().Scope() || slices.ContainsFunc(slices.Collect(x.TypeArgs().Types()), within)
	case *types.Pointer:
		return within(x.Elem())
	case *types.Slice:
		return within(x.Elem())
	case *types.Array:
		return within(x.Elem())
	case *types.Chan:
		return within(x.Elem())
	case *types.Map:
		return within(x.Key()) || within(x.Elem())
	case *types.Tuple:
		return slices.ContainsFunc(tupleTypes(x), within)
	case *types.Signature:
		return within(x.Params()) || within(x.Results())
	case *types.Struct:
		for f := range x.Fields() {
			if within(f.Type()) {
				return true
			}
		}
	}
	return false
}

// evalAll is eval for a call that can have any number of results.
func (u *unfolder) evalAll(f *foldFrame, e ast.Expr) []*foldValue {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && f.info.Types[e].Value == nil {
		return u.call(f, c)
	}
	return []*foldValue{u.expression(f, e)}
}

// evalTo is eval for a place of type t.
func (u *unfolder) evalTo(f *foldFrame, e ast.Expr, t types.Type) *foldValue {
	return u.convert(u.eval(f, e), t, e.Pos())
}

func (u *unfolder) expression(f *foldFrame, e ast.Expr) *foldValue {
	pos := e.Pos()
	if tv := f.info.Types[e]; tv.Value != nil {
		return u.constantValue(f.typ(tv.Type, pos), tv.Value, pos)
	} else if tv.IsNil() {
		return &foldValue{kind: nilVal, t: f.typ(tv.Type, pos)}
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return u.expression(f, x.X)
	case *ast.CallExpr:
		return u.eval(f, x)
	case *ast.Ident:
		return u.name(f, x)
	case *ast.FuncLit:
		// The literal keeps its variables, not the names.
		frame := *f
		frame.vars = map[types.Object]*foldCell{}
		for o, c := range f.vars {
			frame.vars[o] = c
		}
		return &foldValue{kind: functionVal, t: f.typeOf(x), lit: &foldClosure{x, &frame}}
	case *ast.CompositeLit:
		return u.literal(f, x)
	case *ast.UnaryExpr:
		return u.unary(f, x)
	case *ast.BinaryExpr:
		return u.binary(f, x)
	case *ast.SelectorExpr:
		return u.selector(f, x)
	case *ast.IndexExpr:
		if _, ok := f.info.Instances[calledName(x.X)]; ok {
			return u.expression(f, x.X)
		}
		return u.index(f, x)
	case *ast.IndexListExpr:
		return u.expression(f, x.X)
	case *ast.SliceExpr:
		return u.slice(f, x)
	case *ast.StarExpr:
		return u.read(u.place(f, x), pos)
	case *ast.TypeAssertExpr:
		v, _ := u.assertType(f, x, false)
		return v
	}
	u.fail(pos, "an expression that Vergo does not follow: "+types.ExprString(e))
	return nil
}

func calledName(e ast.Expr) *ast.Ident {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return x
	case *ast.SelectorExpr:
		return x.Sel
	}
	return nil
}

func (u *unfolder) name(f *foldFrame, x *ast.Ident) *foldValue {
	switch o := f.info.Uses[x].(type) {
	case *types.Var:
		if c := f.cell(o); c != nil {
			return u.load(c, x.Pos())
		}
		if o.Pkg() != nil && o.Parent() == o.Pkg().Scope() {
			return u.packageVariable(o)
		}
	case *types.Func:
		return u.function(f, x, o)
	}
	u.fail(x.Pos(), "a name that Vergo does not follow: "+x.Name)
	return nil
}

// function is the function that id names, with its type arguments.
func (u *unfolder) function(f *foldFrame, id *ast.Ident, o *types.Func) *foldValue {
	v := &foldValue{kind: functionVal, t: o.Type(), fn: o}
	if inst, ok := f.info.Instances[id]; ok {
		v.t = f.typ(inst.Type, id.Pos())
		for t := range inst.TypeArgs.Types() {
			v.targs = append(v.targs, f.typ(t, id.Pos()))
		}
	}
	return v
}

func (u *unfolder) packageVariable(o *types.Var) *foldValue {
	name := u.names.object(o)
	u.aliased[name] = true
	v := plainValue(o.Type(), foldCode{{v: name}})
	v.heap = u.heap + 1
	return v
}

// place finds the variable or the memory that e names, without a read of it.
func (u *unfolder) place(f *foldFrame, e ast.Expr) foldPlace {
	pos := e.Pos()
	switch x := e.(type) {
	case *ast.ParenExpr:
		return u.place(f, x.X)
	case *ast.Ident:
		if o, ok := f.info.ObjectOf(x).(*types.Var); ok {
			if c := f.cell(o); c != nil {
				return foldPlace{cell: c}
			}
			if o.Pkg() != nil && o.Parent() == o.Pkg().Scope() {
				return foldPlace{code: u.packageVariable(o)}
			}
		}
	case *ast.StarExpr:
		return u.pointee(u.eval(f, x.X), pos)
	case *ast.SelectorExpr:
		if s := f.info.Selections[x]; s != nil && s.Kind() == types.FieldVal {
			return u.fieldPlace(f, x, s.Index())
		}
		if o, ok := f.info.Uses[x.Sel].(*types.Var); ok {
			return foldPlace{code: u.packageVariable(o)}
		}
	case *ast.IndexExpr:
		return u.indexPlace(f, x)
	}
	// A value without a name, such as the struct that a call returns.
	v := u.eval(f, e)
	if v.kind != codeVal {
		c := u.newCell(v.t, "part")
		u.assign(c, v, pos)
		return foldPlace{cell: c, from: v.from}
	}
	return foldPlace{code: v}
}

// pointee is what the pointer v leads to.
func (u *unfolder) pointee(v *foldValue, pos token.Pos) foldPlace {
	switch v.kind {
	case pointerVal:
		return foldPlace{cell: v.cell, from: v.from}
	case nilVal:
		u.panics()
		c := u.newCell(v.t.Underlying().(*types.Pointer).Elem(), "none")
		return foldPlace{cell: c}
	case codeVal:
		c := *v
		c.t, c.code = v.t.Underlying().(*types.Pointer).Elem(), joined("(*", v.code, ")")
		if c.heap == 0 {
			c.heap = u.heap + 1
		}
		return foldPlace{code: &c}
	case lostVal:
		u.lost(v, pos)
	}
	u.fail(pos, "a pointer that Vergo does not follow")
	return foldPlace{}
}

func (u *unfolder) fieldPlace(f *foldFrame, x *ast.SelectorExpr, index []int) foldPlace {
	var at foldPlace
	if isPointerType(f.typeOf(x.X)) {
		at = u.pointee(u.eval(f, x.X), x.X.Pos())
	} else {
		at = u.place(f, x.X)
	}
	for i, n := range index {
		at = u.fieldAt(at, n, x.Pos())
		if i+1 < len(index) && isPointerType(u.placeType(at)) {
			at = u.pointee(u.read(at, x.Pos()), x.Pos())
		}
	}
	return at
}

func (u *unfolder) placeType(p foldPlace) types.Type {
	if p.cell != nil {
		return p.cell.t
	}
	return p.code.t
}

func (u *unfolder) fieldAt(p foldPlace, n int, pos token.Pos) foldPlace {
	if p.cell == nil {
		return foldPlace{code: u.fieldOf(p.code, n, pos)}
	}
	if p.cell.split {
		if p.cell.fields[n] == nil {
			u.fail(pos, "a blank field")
		}
		return foldPlace{cell: p.cell.fields[n], from: p.from, copy: p.copy}
	}
	return foldPlace{code: u.fieldOf(u.load(p.cell, pos).with(p.from), n, pos)}
}

// read returns what is at a place now.
func (u *unfolder) read(p foldPlace, pos token.Pos) *foldValue {
	if p.cell != nil {
		if u.st.dead && u.st.vals[p.cell] == nil && !p.cell.split {
			return u.nothing(p.cell.t, pos)
		}
		if u.st.dead {
			return u.nothing(p.cell.t, pos)
		}
		return u.load(p.cell, pos).with(p.from)
	}
	if p.code.heap == 0 {
		return p.code // a field of a struct in a variable
	}
	v := u.temporary(p.code.t, p.code.code, p.entry)
	v.heap, v.from = p.code.heap, p.code.from
	u.check(pos, p.code)
	return v
}

// nothing is a value for code that never runs.
func (u *unfolder) nothing(t types.Type, pos token.Pos) *foldValue { return u.zero(t, pos) }

// panics ends the code here.
func (u *unfolder) panics() {
	u.emit(&foldNode{op: foldRun, code: codeOf(`panic("vergo")`), ends: true})
	u.st.dead = true
}

// panicsIfNil ends the code if v is nil.
func (u *unfolder) panicsIfNil(v *foldValue) {
	u.emit(&foldNode{op: foldIf, code: joined("(", v.code, " == nil)"), body: []*foldNode{{op: foldRun, code: codeOf(`panic("vergo")`), ends: true}}})
}

func (u *unfolder) store(p foldPlace, v *foldValue, pos token.Pos) {
	if u.st.dead {
		return
	}
	if p.copy {
		u.fail(pos, "a write to a list of pointers or functions")
	}
	if p.cell != nil {
		u.assign(p.cell, v, pos)
		return
	}
	if p.code.heap == 0 {
		u.fail(pos, "a write to a value")
	}
	if u.inside != nil {
		u.fail(pos, "a function literal that changes something")
	}
	v = u.convert(v, p.code.t, pos)
	u.check(pos, p.code, v)
	u.emit(&foldNode{op: foldRun, code: joined(p.code.code, " = ", u.code(v, pos))})
	u.changes()
}

func (u *unfolder) selector(f *foldFrame, x *ast.SelectorExpr) *foldValue {
	calling := u.calling
	u.calling = false
	s := f.info.Selections[x]
	if s == nil {
		switch o := f.info.Uses[x.Sel].(type) {
		case *types.Var:
			return u.packageVariable(o)
		case *types.Func:
			return u.function(f, x.Sel, o)
		}
		u.fail(x.Pos(), "a name that Vergo does not follow: "+x.Sel.Name)
	}
	switch s.Kind() {
	case types.FieldVal:
		return u.read(u.fieldPlace(f, x, s.Index()), x.Pos())
	case types.MethodVal:
		fn, recv := u.method(f, x, s)
		if recv.kind == codeVal && types.IsInterface(recv.t) && !calling {
			u.panicsIfNil(recv)
		}
		return &foldValue{kind: functionVal, t: f.typeOf(x), fn: fn, recv: u.settle(recv, x.Pos()), from: recv.from, heap: recv.heap}
	}
	u.fail(x.Pos(), "a method expression")
	return nil
}

// method returns the method that x selects and its receiver, with the type that
// the method declares. The function is nil if the receiver is an interface of
// which nothing is known.
func (u *unfolder) method(f *foldFrame, x *ast.SelectorExpr, s *types.Selection) (*types.Func, *foldValue) {
	fn := s.Obj().(*types.Func)
	pos := x.Pos()
	if _, param := types.Unalias(f.info.TypeOf(x.X)).(*types.TypeParam); param {
		u.fail(pos, "a method of a type parameter")
	}
	path := s.Index()
	path = path[:len(path)-1]
	want := fn.Signature().Recv().Type()
	var at foldPlace
	if types.IsInterface(want) && len(path) == 0 {
		return u.dynamic(u.eval(f, x.X), fn, pos)
	}
	if isPointerType(f.typeOf(x.X)) {
		p := u.eval(f, x.X)
		if len(path) == 0 && isPointerType(want) {
			return fn, p
		}
		at = u.pointee(p, pos)
	} else {
		at = u.place(f, x.X)
	}
	return u.receiver(fn, at, path, pos)
}

// receiver follows embedded fields to the receiver of fn.
func (u *unfolder) receiver(fn *types.Func, at foldPlace, path []int, pos token.Pos) (*types.Func, *foldValue) {
	want := fn.Signature().Recv().Type()
	for i, n := range path {
		at = u.fieldAt(at, n, pos)
		if isPointerType(u.placeType(at)) {
			p := u.read(at, pos)
			if i+1 == len(path) && isPointerType(want) {
				return fn, p
			}
			at = u.pointee(p, pos)
		}
	}
	if types.IsInterface(want) {
		return u.dynamic(u.read(at, pos), fn, pos)
	}
	if isPointerType(want) {
		return fn, u.address(at, want, pos)
	}
	return fn, u.read(at, pos)
}

// dynamic finds the method of the value in an interface.
func (u *unfolder) dynamic(v *foldValue, fn *types.Func, pos token.Pos) (*types.Func, *foldValue) {
	switch v.kind {
	case boxVal:
		t := v.inner.t
		o, path, _ := types.LookupFieldOrMethod(t, false, fn.Pkg(), fn.Name())
		m, ok := o.(*types.Func)
		if !ok {
			u.fail(pos, "a method that Vergo does not find")
		}
		path = path[:len(path)-1]
		if isPointerType(t) {
			if len(path) == 0 && isPointerType(m.Signature().Recv().Type()) {
				return m, v.inner.with(v.from)
			}
			return u.receiver(m, u.pointee(v.inner.with(v.from), pos), path, pos)
		}
		if len(path) == 0 {
			return m, v.inner.with(v.from)
		}
		c := u.newCell(t, "part")
		u.assign(c, v.inner, pos)
		return u.receiver(m, foldPlace{cell: c, from: v.from}, path, pos)
	case nilVal:
		u.panics()
		return fn, v
	case lostVal:
		u.lost(v, pos)
	}
	return fn, v
}

// address returns a pointer to a place.
func (u *unfolder) address(p foldPlace, t types.Type, pos token.Pos) *foldValue {
	if p.copy {
		u.fail(pos, "a pointer to an element of a list of pointers or functions")
	}
	if p.cell != nil {
		return &foldValue{kind: pointerVal, t: t, cell: p.cell, from: p.from}
	}
	if p.code.heap == 0 {
		u.fail(pos, "the address of a value")
	}
	v := combined(t, joined("(&", p.code.code, ")"), p.code)
	return u.temporaryOf(v, false)
}

func (u *unfolder) temporaryOf(v *foldValue, pure bool) *foldValue {
	out := u.temporary(v.t, v.code, pure)
	out.heap, out.from = v.heap, v.from
	return out
}

func (u *unfolder) unary(f *foldFrame, x *ast.UnaryExpr) *foldValue {
	t := f.typeOf(x)
	switch x.Op {
	case token.AND:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
			v := u.literal(f, lit)
			c := u.newCell(v.t, "new")
			u.assign(c, v, x.Pos())
			return &foldValue{kind: pointerVal, t: t, cell: c, from: v.from, heap: v.heap}
		}
		p := u.place(f, x.X)
		if p.cell == nil {
			switch ast.Unparen(x.X).(type) {
			case *ast.IndexExpr, *ast.SelectorExpr:
			default:
				u.fail(x.Pos(), "the address of a value")
			}
		}
		return u.address(p, t, x.Pos())
	case token.NOT:
		v := u.convert(u.eval(f, x.X), types.Default(t), x.Pos())
		if v.truth != nil {
			return u.convert(u.truth(!constant.BoolVal(v.truth)), types.Default(t), x.Pos())
		}
		return combined(t, negated(u.code(v, x.Pos())), v)
	case token.SUB, token.ADD, token.XOR:
		v := u.eval(f, x.X)
		if floatType(t) && (v.truth == nil || constant.Sign(v.truth) == 0) {
			u.noZero(x.Pos(), v)
		}
		return combined(t, joined("("+x.Op.String(), u.code(v, x.Pos()), ")"), v)
	}
	u.fail(x.Pos(), "an operation that Vergo does not follow: "+x.Op.String())
	return nil
}

func (u *unfolder) binary(f *foldFrame, x *ast.BinaryExpr) *foldValue {
	pos := x.OpPos
	if x.Op == token.LAND || x.Op == token.LOR {
		return u.shortCircuit(f, x)
	}
	a := u.eval(f, x.X)
	b := u.eval(f, x.Y)
	u.check(pos, a)
	if x.Op == token.EQL || x.Op == token.NEQ {
		if a.kind != lostVal && b.kind != lostVal {
			a, b = u.together(a, b, pos)
		}
		v := u.equal(a, b, pos)
		if x.Op == token.EQL {
			return v
		}
		if v.truth != nil {
			return u.truth(!constant.BoolVal(v.truth))
		}
		if a.kind == nilVal || b.kind == nilVal {
			if a.kind == nilVal {
				a = b
			}
			return combined(types.Typ[types.Bool], joined("(", u.code(a, pos), " != nil)"), a)
		}
		if a.kind == codeVal && b.kind == codeVal && strictlyComparable(a.t) && strictlyComparable(b.t) {
			a, b = u.together(a, b, pos)
			return combined(types.Typ[types.Bool], joined("(", u.code(a, pos), " != ", u.code(b, pos), ")"), a, b)
		}
		return combined(types.Typ[types.Bool], negated(v.code), v)
	}
	return u.arithmetic(x.Op, a, b, f.typeOf(x), pos)
}

// arithmetic is a op b for operands that the caller has checked.
func (u *unfolder) arithmetic(op token.Token, a, b *foldValue, t types.Type, pos token.Pos) *foldValue {
	switch op {
	case token.LSS, token.LEQ, token.GTR, token.GEQ:
		if a.truth != nil && b.truth != nil {
			return u.truth(constant.Compare(a.truth, op, b.truth))
		}
		return combined(types.Typ[types.Bool], joined("(", u.code(a, pos), " "+op.String()+" ", u.code(b, pos), ")"), a, b)
	}
	t = types.Default(t)
	v := combined(t, joined("(", u.code(a, pos), " "+op.String()+" ", u.code(b, pos), ")"), a, b)
	if floatType(t) && (op == token.MUL || op == token.QUO) {
		u.noZero(pos, a, b)
	}
	switch op {
	case token.QUO, token.REM:
		if floatType(t) || b.truth != nil && constant.Sign(b.truth) != 0 {
			return v
		}
		return u.temporaryOf(v, false)
	case token.SHL, token.SHR:
		if basic, ok := b.t.Underlying().(*types.Basic); b.truth == nil && (!ok || basic.Info()&types.IsUnsigned == 0) {
			return u.temporaryOf(v, false)
		}
	}
	return v
}

// noZero stops at a float operation without a variable. Go computes it as a
// constant, which is never -0. The result of the running code can be.
func (u *unfolder) noZero(pos token.Pos, vs ...*foldValue) {
	for _, v := range vs {
		if slices.ContainsFunc(v.code, func(b foldBit) bool { return b.v != "" }) {
			return
		}
	}
	u.fail(pos, "a float operation on constants")
}

func floatType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsFloat != 0
}

// together gives two operands of a comparison one type.
func (u *unfolder) together(a, b *foldValue, pos token.Pos) (*foldValue, *foldValue) {
	literal := func(v *foldValue) bool { return v.kind == nilVal && (v.t == nil || isUntypedNil(v.t)) }
	switch {
	case literal(a) || a.kind == nilVal && types.IsInterface(a.t) == types.IsInterface(b.t):
		a = &foldValue{kind: nilVal, t: b.t}
	case literal(b) || b.kind == nilVal && types.IsInterface(a.t) == types.IsInterface(b.t):
		b = &foldValue{kind: nilVal, t: a.t}
	case types.IsInterface(a.t) && !types.IsInterface(b.t):
		b = u.convert(b, a.t, pos)
	case types.IsInterface(b.t) && !types.IsInterface(a.t):
		a = u.convert(a, b.t, pos)
	}
	return a, b
}

func (u *unfolder) equal(a, b *foldValue, pos token.Pos) *foldValue {
	for _, v := range []*foldValue{a, b} {
		if v.kind == lostVal {
			u.lost(v, pos)
		}
	}
	a, b = u.together(a, b, pos)
	if b.kind == nilVal {
		a, b = b, a
	}
	if a.kind == nilVal {
		switch b.kind {
		case nilVal:
			return u.truth(true)
		case codeVal:
			if b.truth == nil {
				return combined(types.Typ[types.Bool], joined("(", b.code, " == nil)"), b)
			}
		case pointerVal, functionVal, boxVal, contextVal, listVal, typeVal:
			return u.truth(false)
		}
		u.fail(pos, "a comparison with nil")
	}
	if a.kind == boxVal && b.kind == boxVal {
		if !types.Identical(a.inner.t, b.inner.t) {
			return u.truth(false)
		}
		if !types.Comparable(a.inner.t) || !strictlyComparable(a.inner.t) {
			u.fail(pos, "a comparison that can panic")
		}
		if zeroSize(a.inner.t) && structOf(a.inner.t) != nil {
			return u.truth(true) // such as two keys of a context
		}
		return u.equal(a.inner, b.inner, pos)
	}
	if a.kind == pointerVal && b.kind == pointerVal {
		if a.cell != b.cell && zeroSize(a.cell.t) {
			u.fail(pos, "a comparison of pointers to empty structs")
		}
		return u.truth(a.cell == b.cell)
	}
	if a.kind == typeVal && b.kind == typeVal {
		return u.truth(types.Identical(a.shows, b.shows))
	}
	if a.truth != nil && b.truth != nil && lockType(a.t) == "" {
		return u.truth(constant.Compare(a.truth, token.EQL, b.truth))
	}
	if t, ok := a.t.Underlying().(*types.Basic); ok && t.Info()&(types.IsInteger|types.IsString|types.IsBoolean) != 0 && same(a, b) {
		u.check(pos, a, b)
		return u.truth(true) // the same variables now
	}
	v := combined(types.Typ[types.Bool], joined("(", u.code(a, pos), " == ", u.code(b, pos), ")"), a, b)
	if !strictlyComparable(a.t) || !strictlyComparable(b.t) {
		return u.temporaryOf(v, false) // It can panic.
	}
	return v
}

// zeroSize reports whether variables of type t can have the same address.
func zeroSize(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Struct:
		for f := range x.Fields() {
			if !zeroSize(f.Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return x.Len() == 0 || zeroSize(x.Elem())
	}
	return false
}

// strictlyComparable reports whether == never panics for values of type t.
func strictlyComparable(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Interface:
		return false
	case *types.Struct:
		for f := range x.Fields() {
			if !strictlyComparable(f.Type()) {
				return false
			}
		}
	case *types.Array:
		return strictlyComparable(x.Elem())
	}
	return types.Comparable(t)
}

// shortCircuit runs the right side of && and || only if Go does.
func (u *unfolder) shortCircuit(f *foldFrame, x *ast.BinaryExpr) *foldValue {
	and := x.Op == token.LAND
	t := types.Default(f.typeOf(x))
	a := u.evalTo(f, x.X, t)
	if a.truth != nil {
		if constant.BoolVal(a.truth) != and {
			return a
		}
		return u.evalTo(f, x.Y, t)
	}
	if u.st.dead {
		return a
	}
	// Try it without a branch, which is right if the right side needs no code.
	out, st, seq, heap, count, suffix := u.out, u.st.clone(), u.seq, u.heap, u.region.count[x.OpPos], u.suffix
	path := *u.path
	var list []*foldNode
	u.out = &list
	b := u.evalTo(f, x.Y, t)
	if len(list) == 0 && u.path.pos == path.pos && !u.st.dead && b.kind == codeVal {
		u.out = out
		op := " || "
		if and {
			op = " && "
		}
		return combined(t, joined("(", u.code(a, x.OpPos), op, u.code(b, x.OpPos), ")"), a, b)
	}
	u.path.pos, u.path.choices, u.path.nodes = path.pos, path.choices, path.nodes
	u.out, u.st, u.seq, u.heap, u.suffix = out, st, seq, heap, suffix
	u.region.count = maps1(u.region.count, x.OpPos, count)
	c := u.newCell(t, "both")
	right := func() { u.assign(c, u.eval(f, x.Y), x.OpPos) }
	fixed := func() { u.assign(c, u.truth(!and), x.OpPos) }
	if and {
		u.branch(x.OpPos, a, false, right, fixed)
	} else {
		u.branch(x.OpPos, a, false, fixed, right)
	}
	return u.read(foldPlace{cell: c}, x.OpPos)
}

func (u *unfolder) index(f *foldFrame, x *ast.IndexExpr) *foldValue {
	p := u.indexPlace(f, x)
	if p.cell == nil && !p.entry && p.code.heap == 0 {
		// A byte of a string or an element of an array in a variable.
		return u.temporaryOf(p.code, false)
	}
	return u.read(p, x.Pos())
}

func (u *unfolder) indexPlace(f *foldFrame, x *ast.IndexExpr) foldPlace {
	pos := x.Pos()
	t := f.typeOf(x.X)
	switch c := t.Underlying().(type) {
	case *types.Map:
		m := u.eval(f, x.X)
		k := u.evalTo(f, x.Index, c.Key())
		u.check(pos, m)
		v := combined(c.Elem(), joined(u.code(m, pos), "[", u.code(k, pos), "]"), m, k)
		if v.heap == 0 {
			v.heap = u.heap + 1
		}
		// A key with an interface can hold something that a map cannot.
		return foldPlace{code: v, entry: strictlyComparable(c.Key())}
	case *types.Slice, *types.Pointer, *types.Basic:
		xs := u.eval(f, x.X)
		i := u.eval(f, x.Index)
		u.check(pos, xs)
		if xs.kind == listVal {
			if i.truth != nil {
				if n, ok := constant.Int64Val(constant.ToInt(i.truth)); ok && n >= 0 && n < int64(len(xs.elems)) {
					cell := u.newCell(xs.elems[n].t, "element")
					u.assign(cell, xs.elems[n], pos)
					return foldPlace{cell: cell, copy: true, from: append(slices.Clip(xs.from), i.from...)}
				}
			}
			u.fail(pos, "an element of a list of pointers or functions")
		}
		if xs.kind == pointerVal {
			u.fail(pos, "an element behind a pointer to an array")
		}
		elem := f.typeOf(x)
		v := combined(types.Default(elem), joined(u.code(xs, pos), "[", u.code(i, pos), "]"), xs, i)
		if v.heap == 0 {
			if _, text := c.(*types.Basic); !text {
				v.heap = u.heap + 1
			}
		}
		return foldPlace{code: v}
	case *types.Array:
		p := u.place(f, x.X)
		i := u.eval(f, x.Index)
		if p.cell != nil {
			// The array is one variable, and each write to an element changes it.
			v := combined(c.Elem(), joined(foldCode{{v: p.cell.name}}, "[", u.code(i, pos), "]"), i)
			v.heap = u.heap + 1
			v.from = append(slices.Clip(v.from), p.from...)
			u.dirty(p.cell)
			u.aliased[p.cell.name] = true
			return foldPlace{code: v}
		}
		v := combined(c.Elem(), joined(p.code.code, "[", u.code(i, pos), "]"), p.code, i)
		return foldPlace{code: v}
	}
	u.fail(pos, "an index that Vergo does not follow")
	return foldPlace{}
}

// dirty forgets what is known about a variable that other code can change.
func (u *unfolder) dirty(c *foldCell) {
	if u.st.dead {
		return
	}
	v := u.st.vals[c]
	if v == nil || !v.written() {
		u.fail(token.NoPos, "a variable that Vergo does not follow")
	}
	u.st.vals[c] = u.self(c)
}

func (u *unfolder) slice(f *foldFrame, x *ast.SliceExpr) *foldValue {
	pos := x.Pos()
	t := f.typeOf(x)
	var base *foldValue
	if _, array := f.typeOf(x.X).Underlying().(*types.Array); array {
		p := u.place(f, x.X)
		if p.cell != nil {
			u.dirty(p.cell)
			u.aliased[p.cell.name] = true
			base = plainValue(p.cell.t, foldCode{{v: p.cell.name}})
			base.heap, base.from = u.heap+1, p.from
		} else {
			base = p.code
		}
	} else {
		base = u.eval(f, x.X)
	}
	code := joined(u.code(base, pos), "[")
	vs := []*foldValue{base}
	for i, e := range []ast.Expr{x.Low, x.High, x.Max} {
		if i == 1 || i == 2 && x.Slice3 {
			code = append(code, foldBit{s: ":"})
		}
		if e != nil {
			v := u.eval(f, e)
			vs = append(vs, v)
			code = append(code, u.code(v, pos)...)
		}
	}
	u.check(pos, vs...)
	return u.temporaryOf(combined(types.Default(t), append(code, foldBit{s: "]"}), vs...), false)
}

// literal runs a composite literal.
func (u *unfolder) literal(f *foldFrame, x *ast.CompositeLit) *foldValue {
	pos := x.Pos()
	t := f.typeOf(x)
	element := func(e ast.Expr, t types.Type) *foldValue {
		if lit, ok := e.(*ast.CompositeLit); ok && lit.Type == nil && isPointerType(t) {
			v := u.literal(f, lit)
			if isPointerType(v.t) {
				return v
			}
			c := u.newCell(v.t, "new")
			u.assign(c, v, pos)
			return &foldValue{kind: pointerVal, t: t, cell: c, from: v.from, heap: v.heap}
		}
		return u.evalTo(f, e, t)
	}
	switch c := t.Underlying().(type) {
	case *types.Pointer: // an element &T{} without its type
		v := u.literalOf(f, x, c.Elem(), element)
		cell := u.newCell(c.Elem(), "new")
		u.assign(cell, v, pos)
		return &foldValue{kind: pointerVal, t: t, cell: cell, from: v.from, heap: v.heap}
	}
	return u.literalOf(f, x, t, element)
}

func (u *unfolder) literalOf(f *foldFrame, x *ast.CompositeLit, t types.Type, element func(ast.Expr, types.Type) *foldValue) *foldValue {
	pos := x.Pos()
	var all []*foldValue
	switch c := t.Underlying().(type) {
	case *types.Struct:
		if !u.splits(t) {
			code := codeOf(u.names.typeName(t) + "{")
			for i, e := range x.Elts {
				at := c.Field(i)
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					at, e = f.info.Uses[kv.Key.(*ast.Ident)].(*types.Var), kv.Value
				}
				v := element(e, f.typ(at.Type(), pos))
				all = append(all, v)
				code = append(code, foldBit{s: at.Name() + ": "})
				code = append(append(code, u.code(v, pos)...), foldBit{s: ", "})
			}
			u.check(pos, all...)
			return combined(t, append(code, foldBit{s: "}"}), all...)
		}
		out := u.zero(t, pos)
		for i, e := range x.Elts {
			at := i
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				name := f.info.Uses[kv.Key.(*ast.Ident)]
				at = slices.IndexFunc(slices.Collect(c.Fields()), func(v *types.Var) bool { return v.Name() == name.Name() })
				e = kv.Value
			}
			v := element(e, f.typ(c.Field(at).Type(), pos))
			if out.elems[at] == nil {
				continue
			}
			out.elems[at] = v
			all = append(all, v)
		}
		u.check(pos, all...)
		for _, v := range all {
			w := combined(t, nil, out, v)
			out.from, out.heap = w.from, w.heap
		}
		return out
	case *types.Slice, *types.Array:
		var elem types.Type
		if s, ok := c.(*types.Slice); ok {
			elem = s.Elem()
		} else {
			elem = c.(*types.Array).Elem()
		}
		code := codeOf(u.names.typeName(t) + "{")
		_, slice := c.(*types.Slice)
		keyed, code2 := false, !u.outside || !slice || !u.splits(elem)
		for _, e := range x.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				keyed = true
				k := u.eval(f, kv.Key)
				code = append(append(code, u.code(k, pos)...), foldBit{s: ": "})
				e = kv.Value
			}
			v := element(e, elem)
			all = append(all, v)
			if v.kind == functionVal || !v.written() {
				code2 = false
			}
			if code2 {
				code = append(append(code, u.code(v, pos)...), foldBit{s: ", "})
			}
		}
		u.check(pos, all...)
		if !code2 {
			if _, array := c.(*types.Array); keyed || array {
				u.fail(pos, "an array of pointers or functions")
			}
			return u.listOf(t, all, pos).with(combined(t, nil, all...).from)
		}
		v := combined(t, append(code, foldBit{s: "}"}), all...)
		if _, array := c.(*types.Array); array {
			return v
		}
		return u.temporaryOf(v, true) // new memory, once
	case *types.Map:
		code := codeOf(u.names.typeName(t) + "{")
		for _, e := range x.Elts {
			kv := e.(*ast.KeyValueExpr)
			k, v := element(kv.Key, c.Key()), element(kv.Value, c.Elem())
			all = append(all, k, v)
			code = append(append(code, u.code(k, pos)...), foldBit{s: ": "})
			code = append(append(code, u.code(v, pos)...), foldBit{s: ", "})
		}
		u.check(pos, all...)
		return u.temporaryOf(combined(t, append(code, foldBit{s: "}"}), all...), strictlyComparable(c.Key()))
	}
	u.fail(pos, "a literal that Vergo does not follow")
	return nil
}

func (u *unfolder) listOf(t types.Type, elems []*foldValue, pos token.Pos) *foldValue {
	out := &foldValue{kind: listVal, t: t}
	for _, v := range elems {
		out.elems = append(out.elems, u.settle(v, pos))
	}
	return out
}

// assertType is x.(T). With ok set, it also returns whether that is the type.
func (u *unfolder) assertType(f *foldFrame, x *ast.TypeAssertExpr, ok bool) (v, found *foldValue) {
	return u.asserted(u.eval(f, x.X), f.typeOf(x.Type), ok, x.Pos())
}

func (u *unfolder) asserted(v *foldValue, t types.Type, ok bool, pos token.Pos) (*foldValue, *foldValue) {
	no := func() (*foldValue, *foldValue) {
		if !ok {
			u.panics()
		}
		return u.zero(t, pos), u.truth(false)
	}
	switch v.kind {
	case nilVal:
		return no()
	case boxVal:
		if types.IsInterface(t) {
			if !types.Implements(v.inner.t, t.Underlying().(*types.Interface)) {
				return no()
			}
			c := *v
			c.t = t
			return &c, u.truth(true)
		}
		if !types.Identical(v.inner.t, t) {
			return no()
		}
		c := *v.inner
		c.from, c.heap = v.from, v.heap
		return &c, u.truth(true)
	case codeVal:
		code := joined(u.code(v, pos), ".("+u.names.typeName(t)+")")
		if !ok {
			w := u.temporaryOf(combined(t, code, v), false)
			return w, u.truth(true)
		}
		a, b := u.fresh("t"), u.fresh("ok")
		u.fixed[a], u.fixed[b] = true, true
		u.emit(&foldNode{op: foldSet, to: []string{a, b}, types: []types.Type{t, types.Typ[types.Bool]}, code: code, pure: true})
		return plainValue(t, foldCode{{v: a}}), plainValue(types.Typ[types.Bool], foldCode{{v: b}})
	case lostVal:
		u.lost(v, pos)
	}
	u.fail(pos, "a type assertion that Vergo does not follow")
	return nil, nil
}

// functionCode writes a function that the checked code hands to other code.
func (u *unfolder) functionCode(v *foldValue, pos token.Pos) foldCode {
	if v.fn != nil && v.recv == nil && len(typeParameters(v.fn)) == 0 {
		return codeOf(u.names.object(v.fn))
	}
	if v.lit == nil || u.inside != nil {
		u.fail(pos, "a function goes where Vergo cannot follow it")
	}
	// The literal may only read what is around it. What the variables hold when it
	// runs is what they hold now, because the other code calls it only before it
	// returns, see handsFunction.
	if !u.handing {
		u.fail(pos, "a function goes where Vergo cannot follow it")
	}
	sig := v.t.Underlying().(*types.Signature)
	if sig.Variadic() {
		u.fail(pos, "a function with any number of arguments")
	}
	around := v.lit.frame
	f := &foldFrame{info: around.info, pkg: around.pkg, uses: around.uses, sig: literalSignature(v.lit), vars: map[types.Object]*foldCell{}, around: around, types: around.types}
	code := codeOf("func(")
	var names []string
	for i := range sig.Params().Len() {
		names = append(names, u.fresh("p"))
		u.fixed[names[i]] = true
		code = append(code, foldBit{s: names[i] + " " + u.names.typeName(sig.Params().At(i).Type()) + ", "})
	}
	code = append(code, foldBit{s: ") ("})
	for r := range sig.Results().Variables() {
		code = append(code, foldBit{s: u.names.typeName(r.Type()) + ", "})
	}
	code = append(code, foldBit{s: ") "})
	before, heap, first, region := u.st, u.heap, u.tick, u.region
	u.inside = &foldLiteral{f}
	body := u.explore(func() {
		u.region = &foldRegion{id: fmt.Sprintf("%s/f%d", region.id, pos), boundary: true, count: map[token.Pos]int{}}
		f.results = nil
		for i, id := range literalNames(v.lit.lit.Type) {
			if id != nil && id.Name != "_" {
				t := sig.Params().At(i).Type()
				c := u.newCell(t, id.Name)
				u.assign(c, plainValue(t, foldCode{{v: names[i]}}), pos)
				f.vars[f.info.Defs[id]] = c
			}
		}
		u.resultCells(f, pos)
		u.block(f, v.lit.lit.Body.List)
		if !u.st.dead {
			u.returns(f, pos)
		}
	})
	u.inside = nil
	if u.heap != heap {
		u.fail(pos, "a function literal that changes something")
	}
	for c := range before.vals {
		if u.wrote[c.name] > first {
			u.fail(pos, "a function literal that changes something")
		}
	}
	u.st = before
	return append(code, foldBit{nodes: body, literal: true})
}

// literalSignature has the variables that the code of the literal uses.
func literalSignature(c *foldClosure) *types.Signature {
	return c.frame.info.TypeOf(c.lit).Underlying().(*types.Signature)
}

// literalNames has nil for a parameter without a name.
func literalNames(t *ast.FuncType) []*ast.Ident {
	var out []*ast.Ident
	for _, field := range t.Params.List {
		if len(field.Names) == 0 {
			out = append(out, nil)
		}
		out = append(out, field.Names...)
	}
	return out
}

func maps1(m map[token.Pos]int, k token.Pos, n int) map[token.Pos]int {
	if n == 0 {
		delete(m, k)
	} else {
		m[k] = n
	}
	return m
}
