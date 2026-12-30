package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strings"
)

// call runs a call and returns its results.
func (u *unfolder) call(f *foldFrame, x *ast.CallExpr) []*foldValue {
	if tv := f.info.Types[x.Fun]; tv.IsType() {
		return []*foldValue{u.conversion(u.eval(f, x.Args[0]), f.typ(tv.Type, x.Pos()), x.Pos())}
	}
	if name := builtinName(f.info, x); name != "" {
		return u.builtin(f, x, name)
	}
	fun, args := u.callee(f, x)
	if u.st.dead {
		return u.noResults(f, x)
	}
	u.check(x.Pos(), append([]*foldValue{fun, fun.recv}, args...)...)
	return u.apply(f, x, fun, args)
}

// noResults stands for what a call that never returns gives.
func (u *unfolder) noResults(f *foldFrame, x *ast.CallExpr) []*foldValue {
	var out []*foldValue
	for _, t := range callResults(f, x) {
		out = append(out, u.nothing(t, x.Pos()))
	}
	return out
}

func callResults(f *foldFrame, x *ast.CallExpr) []types.Type {
	switch t := f.typeOf(x).(type) {
	case nil:
		return nil
	case *types.Tuple:
		return tupleTypes(t)
	default:
		if f.info.Types[x].IsVoid() {
			return nil
		}
		return []types.Type{t}
	}
}

// callee evaluates the function and the arguments of a call. Each argument has
// the type of its parameter. Those for ...T have the type T.
func (u *unfolder) callee(f *foldFrame, x *ast.CallExpr) (*foldValue, []*foldValue) {
	if builtinName(f.info, x) != "" || f.info.Types[x.Fun].IsType() {
		u.fail(x.Pos(), "a deferred call of a function that Go defines")
	}
	fun := ast.Unparen(x.Fun)
	switch i := fun.(type) {
	case *ast.IndexExpr:
		if calledName(i.X) != nil && f.info.Instances[calledName(i.X)].Type != nil {
			fun = i.X
		}
	case *ast.IndexListExpr:
		fun = i.X
	}
	var v *foldValue
	if s, ok := fun.(*ast.SelectorExpr); ok {
		u.calling = true
		v = u.selector(f, s)
	} else {
		v = u.eval(f, fun)
	}
	sig, ok := f.typeOf(x.Fun).Underlying().(*types.Signature)
	if !ok {
		u.fail(x.Pos(), "a call that Vergo does not follow")
	}
	var args []*foldValue
	for _, e := range x.Args {
		args = append(args, u.evalAll(f, e)...)
	}
	if u.st.dead {
		return v, nil
	}
	last := sig.Params().Len() - 1
	for i, a := range args {
		var t types.Type
		if sig.Variadic() && i >= last {
			t = sig.Params().At(last).Type()
			if !x.Ellipsis.IsValid() {
				t = t.(*types.Slice).Elem()
			}
		} else {
			t = sig.Params().At(i).Type()
		}
		args[i] = u.convert(a, t, x.Pos())
	}
	return v, args
}

// apply calls fun. The caller has checked the order of the operands.
func (u *unfolder) apply(f *foldFrame, x *ast.CallExpr, fun *foldValue, args []*foldValue) []*foldValue {
	pos := x.Pos()
	switch fun.kind {
	case lostVal:
		u.lost(fun, pos)
	case nilVal:
		u.panics()
		return u.noResults(f, x)
	case codeVal:
		return u.plainCall(f, x, u.code(fun, pos), nil, args, nil, false)
	}
	if fun.kind != functionVal {
		u.fail(pos, "a call that Vergo does not follow")
	}
	if fun.lit != nil {
		around := fun.lit.frame
		frame := &foldFrame{info: around.info, pkg: around.pkg, uses: around.uses, sig: literalSignature(fun.lit), vars: map[types.Object]*foldCell{}, around: around, types: around.types}
		names := literalNames(fun.lit.lit.Type)
		return u.inline(frame, x, args, func(i int) types.Object {
			if names[i] == nil {
				return nil
			}
			return around.info.Defs[names[i]]
		}, fun.lit.lit.Body)
	}
	fn, recv := fun.fn, fun.recv
	if out, ok := u.known(f, x, fn, recv, args); ok {
		return out
	}
	if u.st.dead {
		return u.noResults(f, x)
	}
	outside := recv != nil && types.IsInterface(fn.Signature().Recv().Type())
	src, decl := u.table.declaration(fn)
	if !outside && decl != nil && u.follows(fn.Pkg()) && (len(typeParameters(fn)) == 0 || recv == nil && len(fun.targs) == len(typeParameters(fn))) && u.wants(fun, args) {
		if u.active[fn] >= 3 {
			u.fail(pos, "a function that calls itself")
		}
		u.active[fn]++
		defer func() { u.active[fn]-- }()
		frame := &foldFrame{info: src.info, pkg: fn.Pkg(), uses: src.variableUses(decl), sig: fn.Signature(), vars: map[types.Object]*foldCell{}, types: substitution(typeParameters(fn), fun.targs)}
		if r := fn.Signature().Recv(); r != nil && r.Name() != "" && r.Name() != "_" {
			c := u.newCell(r.Type(), r.Name())
			u.assign(c, recv, pos)
			frame.vars[r] = c
		}
		return u.inline(frame, x, args, func(i int) types.Object { return fn.Signature().Params().At(i) }, decl.Body)
	}
	if recv != nil {
		code := joined(u.code(recv, pos), "."+fn.Name())
		return u.plainCall(f, x, code, recv, args, nil, !outside && calm(fn))
	}
	code := codeOf(u.names.object(fn))
	inferred := f.info.Uses[calledName(x.Fun)] == fn && len(f.types) == 0
	if len(fun.targs) != 0 && !inferred {
		text := "["
		for _, t := range fun.targs {
			text += u.names.typeName(t) + ", "
		}
		code = append(code, foldBit{s: text + "]"})
	}
	return u.plainCall(f, x, code, nil, args, fn, calm(fn))
}

// calmPackage reports whether no function of p changes memory of its caller.
func calmPackage(p *types.Package) bool {
	if p == nil {
		return true // error.Error
	}
	switch p.Path() {
	case "strings", "strconv", "math", "math/bits", "time", "unicode", "unicode/utf8", "errors", "path", "cmp", "crypto/sha256", "encoding/hex":
		return true
	case "fmt":
		return true
	}
	return false
}

// calm reports whether fn changes no memory of its caller.
func calm(fn *types.Func) bool {
	if !calmPackage(fn.Pkg()) {
		return false
	}
	if r := fn.Signature().Recv(); r != nil && isPointerType(r.Type()) {
		return false
	}
	for _, prefix := range []string{"Append", "Encode", "Sscan", "Fscan", "Scan", "Fprint", "Unmarshal", "Read", "Write"} {
		if strings.HasPrefix(fn.Name(), prefix) {
			return false
		}
	}
	return fn.Name() != "As" && (fn.Name() != "Decode" || fn.Pkg().Path() != "encoding/hex")
}

// callsNow reports whether fn calls the function that it gets as argument i only
// before it returns. A function that it stores or returns can come later.
func callsNow(fn *types.Func, i int) bool {
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	switch fn.Pkg().Path() {
	case "sort", "slices", "strings", "bytes", "maps":
	default:
		return false
	}
	sig := fn.Origin().Signature()
	for v := range sig.Results().Variables() {
		if _, ok := v.Type().Underlying().(*types.Signature); ok {
			return false
		}
	}
	if sig.Variadic() && i >= sig.Params().Len()-1 {
		return false
	}
	_, ok := sig.Params().At(i).Type().Underlying().(*types.Signature)
	return ok
}

// wants reports whether the code of fn has to go where the call is.
func (u *unfolder) wants(fun *foldValue, args []*foldValue) bool {
	if u.deep {
		return true
	}
	for _, v := range append([]*foldValue{fun.recv}, args...) {
		if v != nil && (v.kind == boxVal && !isError(v.t) || !v.written()) {
			return true
		}
	}
	return slices.ContainsFunc(tupleTypes(fun.t.Underlying().(*types.Signature).Results()), func(t types.Type) bool { return leadsToObject(t, 0) })
}

// leadsToObject reports whether a value of type t can lead to a struct, a function or
// a value behind an interface.
func leadsToObject(t types.Type, depth int) bool {
	if depth > 4 {
		return true
	}
	switch x := t.Underlying().(type) {
	case *types.Pointer, *types.Signature:
		return true
	case *types.Interface:
		return !isError(t)
	case *types.Struct:
		for f := range x.Fields() {
			if leadsToObject(f.Type(), depth+1) {
				return true
			}
		}
	}
	return false
}

// inline runs the body of a function with the given arguments.
func (u *unfolder) inline(frame *foldFrame, x *ast.CallExpr, args []*foldValue, param func(int) types.Object, body *ast.BlockStmt) []*foldValue {
	pos := x.Pos()
	if u.depth++; u.depth > maxFoldDepth {
		u.fail(pos, "calls that are too deep")
	}
	defer func() { u.depth-- }()
	sig := frame.sig
	n := sig.Params().Len()
	if sig.Variadic() && !x.Ellipsis.IsValid() {
		rest := slices.Clone(args[n-1:])
		t := frame.typ(sig.Params().At(n-1).Type(), pos)
		var list *foldValue
		switch {
		case len(rest) == 0:
			list = &foldValue{kind: nilVal, t: t}
		case u.outside && u.splits(t.(*types.Slice).Elem()) || slices.ContainsFunc(rest, func(v *foldValue) bool { return !v.written() }):
			list = u.listOf(t, rest, pos)
		default:
			code := codeOf(u.names.typeName(t) + "{")
			for _, v := range rest {
				code = append(append(code, u.code(v, pos)...), foldBit{s: ", "})
			}
			list = u.temporary(t, append(code, foldBit{s: "}"}), true)
		}
		args = append(slices.Clone(args[:n-1]), list)
	}
	for i, v := range args {
		o := param(i)
		if o == nil || o.Name() == "" || o.Name() == "_" {
			continue
		}
		c := u.newCell(frame.typ(sig.Params().At(i).Type(), pos), o.Name())
		u.assign(c, v, pos)
		frame.vars[o] = c
	}
	u.resultCells(frame, pos)
	u.labelled(x.Lparen, func(r *foldRegion) {
		frame.region = r
		u.block(frame, body.List)
		if !u.st.dead {
			u.returns(frame, pos)
		}
	})
	var out []*foldValue
	for _, c := range frame.results {
		if u.st.dead {
			out = append(out, u.nothing(c.t, pos))
			continue
		}
		out = append(out, u.load(c, pos)) // A pointer to it can stay.
	}
	return out
}

// plainCall leaves a call as it is. known is the function, or nil if it is not
// known.
func (u *unfolder) plainCall(f *foldFrame, x *ast.CallExpr, fun foldCode, recv *foldValue, args []*foldValue, known *types.Func, calm bool) []*foldValue {
	pos := x.Pos()
	code := append(slices.Clone(fun), foldBit{s: "("})
	handing := u.handing
	for i, a := range args {
		if i != 0 {
			code = append(code, foldBit{s: ", "})
		}
		u.handing = a.kind == functionVal && callsNow(known, i)
		code = append(code, u.code(a, pos)...)
	}
	u.handing = handing
	if x.Ellipsis.IsValid() {
		code = append(code, foldBit{s: "..."})
	}
	code = append(code, foldBit{s: ")"})
	for _, v := range append([]*foldValue{recv}, args...) {
		if v != nil && v.kind == boxVal {
			v = v.inner
		}
		if v != nil && v.kind == pointerVal {
			if u.inside != nil {
				u.fail(pos, "a function literal that changes something")
			}
			u.dirty(v.cell)
			u.tick++
			u.wrote[v.cell.name] = u.tick
		}
	}
	if !calm || slices.ContainsFunc(append([]*foldValue{recv}, args...), func(v *foldValue) bool { return u.callsBack(v) }) {
		u.changes()
	}
	ts := callResults(f, x)
	if len(ts) == 0 {
		u.emit(&foldNode{op: foldRun, code: code})
		return nil
	}
	n := &foldNode{op: foldSet, types: ts, code: code}
	var out []*foldValue
	for _, t := range ts {
		name := u.fresh("t")
		u.fixed[name] = true
		n.to = append(n.to, name)
		out = append(out, plainValue(t, foldCode{{v: name}}))
	}
	u.emit(n)
	return out
}

// callsBack reports whether a function that gets v can run code of the module with
// it: a function, or a method such as String, Error or Is.
func (u *unfolder) callsBack(v *foldValue) bool {
	switch {
	case v == nil || v.kind == nilVal:
		return false
	case v.kind == functionVal:
		return v.lit == nil // Literals change nothing, see functionCode.
	case v.kind == boxVal:
		return u.callsBack(v.inner)
	}
	return u.hasOwnMethods(v.t, 0)
}

// hasOwnMethods reports whether a value of type t can have methods of the module.
func (u *unfolder) hasOwnMethods(t types.Type, depth int) bool {
	if depth > 4 {
		return true
	}
	if named, ok := types.Unalias(t).(*types.Named); ok && named.Obj().Pkg() != nil {
		if !sameModule(u.names.root.Pkg(), named.Obj().Pkg()) {
			return types.IsInterface(t) // A type of another module has methods of that module.
		}
		if types.NewMethodSet(types.NewPointer(t)).Len() != 0 {
			return true
		}
	}
	switch x := t.Underlying().(type) {
	case *types.Interface, *types.Signature:
		return true
	case *types.Pointer:
		return u.hasOwnMethods(x.Elem(), depth+1)
	case *types.Slice:
		return u.hasOwnMethods(x.Elem(), depth+1)
	case *types.Array:
		return u.hasOwnMethods(x.Elem(), depth+1)
	case *types.Map:
		return u.hasOwnMethods(x.Key(), depth+1) || u.hasOwnMethods(x.Elem(), depth+1)
	case *types.Struct:
		for f := range x.Fields() {
			if u.hasOwnMethods(f.Type(), depth+1) {
				return true
			}
		}
	}
	return false
}

// recovers reports whether a deferred function can stop a panic. Only its own code
// can, and not what it calls.
func (u *unfolder) recovers(fun *foldValue) bool {
	var info *types.Info
	var body ast.Node
	switch {
	case fun.kind != functionVal || fun.recv != nil && types.IsInterface(fun.fn.Signature().Recv().Type()) && fun.recv.kind != contextVal:
		return true
	case fun.lit != nil:
		info, body = fun.lit.frame.info, fun.lit.lit.Body
	default:
		src, decl := u.table.declaration(fun.fn)
		if decl == nil {
			return false
		}
		info, body = src.info, decl.Body
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			b, ok := info.Uses[id].(*types.Builtin)
			found = found || ok && b.Name() == "recover"
		}
		return !found
	})
	return found
}

// known runs calls of locks, contexts and types that package reflect shows.
func (u *unfolder) known(f *foldFrame, x *ast.CallExpr, fn *types.Func, recv *foldValue, args []*foldValue) ([]*foldValue, bool) {
	pos := x.Pos()
	if recv != nil && recv.kind == pointerVal && lockType(recv.cell.t) != "" {
		u.lock(f, x, fn, recv.cell, args)
		return nil, true
	}
	if recv != nil && recv.kind == contextVal {
		return u.contextMethod(f, x, fn, recv, args), true
	}
	if recv != nil && recv.kind == typeVal {
		return []*foldValue{u.typeMethod(f, x, fn, recv.shows)}, true
	}
	if recv == nil && fn.FullName() == "reflect.TypeOf" {
		switch v := args[0]; v.kind {
		case boxVal:
			return []*foldValue{{kind: typeVal, t: f.typeOf(x), shows: v.inner.t}}, true
		case nilVal:
			return []*foldValue{{kind: nilVal, t: f.typeOf(x)}}, true
		}
	}
	if fn.Pkg() == nil || fn.Pkg().Path() != "context" || recv != nil {
		return nil, false
	}
	switch fn.Name() {
	case "Background", "TODO":
		return []*foldValue{{kind: contextVal, t: f.typeOf(x), fn: fn}}, true
	case "WithValue":
		parent, key, value := args[0], args[1], args[2]
		if parent.kind == nilVal || key.kind == nilVal {
			u.panics()
			return u.noResults(f, x), true
		}
		if key.kind != boxVal || !strictlyComparable(key.inner.t) || parent.kind != contextVal && parent.kind != codeVal {
			u.fail(pos, "a context that Vergo does not follow")
		}
		u.contexts = true
		if parent.kind == codeVal { // It can be nil.
			u.panicsIfNil(parent)
		}
		return []*foldValue{{kind: contextVal, t: f.typeOf(x), parent: u.settle(parent, pos), key: u.settle(key, pos), value: u.settle(value, pos)}}, true
	}
	return nil, false
}

// typeMethod runs a method of reflect.Type for the type t.
func (u *unfolder) typeMethod(f *foldFrame, x *ast.CallExpr, fn *types.Func, t types.Type) *foldValue {
	t = types.Unalias(t)
	switch fn.Name() {
	case "Kind":
		if k := kindOf(t); k != reflect.Invalid {
			return u.constantValue(f.typeOf(x), constant.MakeInt64(int64(k)), x.Pos())
		}
	case "Name":
		switch n := t.(type) {
		case *types.Basic:
			return u.constantValue(f.typeOf(x), constant.MakeString(types.Typ[n.Kind()].Name()), x.Pos())
		case *types.Named:
			if n.TypeArgs().Len() == 0 {
				return u.constantValue(f.typeOf(x), constant.MakeString(n.Obj().Name()), x.Pos())
			}
		default:
			return u.constantValue(f.typeOf(x), constant.MakeString(""), x.Pos())
		}
	}
	u.fail(x.Pos(), "a method of reflect.Type that Vergo does not follow")
	return nil
}

func kindOf(t types.Type) reflect.Kind {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case x.Kind() >= types.Bool && x.Kind() <= types.Complex128:
			return reflect.Kind(x.Kind()) // Both packages have the same order.
		case x.Kind() == types.String:
			return reflect.String
		}
	case *types.Pointer:
		return reflect.Pointer
	case *types.Slice:
		return reflect.Slice
	case *types.Array:
		return reflect.Array
	case *types.Map:
		return reflect.Map
	case *types.Struct:
		return reflect.Struct
	case *types.Signature:
		return reflect.Func
	case *types.Chan:
		return reflect.Chan
	}
	return reflect.Invalid
}

func (u *unfolder) rootContext(v *foldValue) foldCode { return codeOf(u.names.object(v.fn) + "()") }

func (u *unfolder) contextMethod(f *foldFrame, x *ast.CallExpr, fn *types.Func, ctx *foldValue, args []*foldValue) []*foldValue {
	pos := x.Pos()
	u.contexts = true
	at := ctx
	for ; at != nil && at.kind == contextVal && at.parent != nil; at = at.parent {
		if fn.Name() != "Value" {
			continue
		}
		equal := u.equal(at.key, args[0], pos)
		if equal.truth == nil {
			u.fail(pos, "a context whose key Vergo does not know")
		}
		if constant.BoolVal(equal.truth) {
			return []*foldValue{at.value}
		}
	}
	if at.kind != contextVal {
		u.fail(pos, "a value of a context from outside")
	}
	switch fn.Name() {
	case "Value", "Err":
		return u.noResults(f, x) // nil
	case "Deadline":
		return u.noResults(f, x) // no time, and false
	}
	u.fail(pos, "a channel")
	return nil
}

// lock runs a method of a lock or a sync.Once that the rule made. No other
// goroutine has it, so the call returns only if the lock is free.
func (u *unfolder) lock(f *foldFrame, x *ast.CallExpr, fn *types.Func, c *foldCell, args []*foldValue) {
	pos := x.Pos()
	v := u.st.vals[c]
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	held := constant.BoolVal(v.truth)
	set := func(b bool, how foldCode) {
		u.tick++
		u.wrote[c.name] = u.tick
		u.st.vals[c] = &foldValue{t: c.t, truth: constant.MakeBool(b), code: how}
	}
	switch fn.Name() {
	case "Lock", "RLock":
		if held {
			u.fail(pos, "a lock that the code already holds")
		}
		set(true, codeOf(fn.Name()))
	case "Unlock", "RUnlock":
		if !held || v.code[0].s != strings.Replace(fn.Name(), "Unlock", "Lock", 1) {
			u.fail(pos, "a lock that the code does not hold")
		}
		set(false, nil)
	case "Do":
		if held {
			if v.code[0].s != "done" {
				u.fail(pos, "a sync.Once that waits for itself")
			}
			return
		}
		set(true, codeOf("runs"))
		call := &ast.CallExpr{Fun: x.Args[0], Lparen: x.Lparen, Rparen: x.Rparen}
		if len(callResults(f, call)) == 0 {
			u.apply(f, call, args[0], nil)
		}
		if !u.st.dead {
			set(true, codeOf("done"))
		}
	default:
		u.fail(pos, "a method of a lock that Vergo does not follow")
	}
}

func (u *unfolder) conversion(v *foldValue, t types.Type, pos token.Pos) *foldValue {
	if v.kind == lostVal {
		u.lost(v, pos)
	}
	if types.IsInterface(t) || types.Identical(v.t, t) || v.kind == nilVal {
		return u.convert(v, t, pos)
	}
	switch v.kind {
	case functionVal, listVal:
		c := *v
		c.t = t
		return &c
	case structVal:
		if u.splits(t) {
			c := *v
			c.t = t
			return &c
		}
	case codeVal:
		out := combined(t, joined(u.names.typeName(t)+"(", u.code(v, pos), ")"), v)
		if floatType(t) {
			if v.truth == nil {
				u.noZero(pos, v)
			} else if small, _ := constant.Float32Val(v.truth); small == 0 && constant.Sign(v.truth) != 0 {
				u.noZero(pos, v)
			}
		}
		from, _ := v.t.Underlying().(*types.Basic)
		to, _ := t.Underlying().(*types.Basic)
		switch {
		case from != nil && to != nil:
			if from.Kind() == to.Kind() {
				out.truth = v.truth
			}
			return out
		case from != nil:
			return u.temporaryOf(out, true) // new memory
		case to != nil: // string(bytes) reads the bytes now
			if out.heap == 0 {
				out.heap = u.heap + 1
			}
			return u.temporaryOf(out, true)
		}
		if _, slice := v.t.Underlying().(*types.Slice); slice && !types.Identical(v.t.Underlying(), t.Underlying()) {
			return u.temporaryOf(out, false) // an array, or a pointer to one
		}
		return out
	}
	u.fail(pos, "a conversion that Vergo does not follow")
	return nil
}

func (u *unfolder) builtin(f *foldFrame, x *ast.CallExpr, name string) []*foldValue {
	pos := x.Pos()
	if name == "make" || name == "new" {
		t := f.typeOf(x.Args[0])
		if name == "new" {
			if !f.info.Types[x.Args[0]].IsType() {
				v := u.eval(f, x.Args[0])
				c := u.newCell(types.Default(v.t), "new")
				u.assign(c, v, pos)
				return []*foldValue{{kind: pointerVal, t: f.typeOf(x), cell: c, from: v.from, heap: v.heap}}
			}
			c := u.newCell(t, "new")
			u.assign(c, u.zero(t, pos), pos)
			return []*foldValue{{kind: pointerVal, t: f.typeOf(x), cell: c}}
		}
		code := codeOf("make(" + u.names.typeName(t))
		var sizes []*foldValue
		for _, e := range x.Args[1:] {
			v := u.eval(f, e)
			sizes = append(sizes, v)
			code = append(append(code, foldBit{s: ", "}), u.code(v, pos)...)
		}
		u.check(pos, sizes...)
		return []*foldValue{u.temporaryOf(combined(t, append(code, foldBit{s: ")"}), sizes...), len(sizes) == 0)}
	}
	var args []*foldValue
	for _, e := range x.Args {
		args = append(args, u.evalAll(f, e)...)
	}
	if u.st.dead {
		return u.noResults(f, x)
	}
	for _, v := range args {
		if v.kind == lostVal {
			u.lost(v, pos)
		}
	}
	u.check(pos, args...)
	integer := types.Typ[types.Int]
	write := func(code foldCode) {
		if u.inside != nil {
			u.fail(pos, "a function literal that changes something")
		}
		u.emit(&foldNode{op: foldRun, code: code})
		u.changes()
	}
	switch name {
	case "len", "cap":
		v := args[0]
		switch v.kind {
		case nilVal:
			n := int64(0)
			if ptr, ok := v.t.Underlying().(*types.Pointer); ok {
				n = ptr.Elem().Underlying().(*types.Array).Len()
			}
			return []*foldValue{u.constantValue(integer, constant.MakeInt64(n), pos)}
		case listVal:
			if name == "len" {
				return []*foldValue{u.constantValue(integer, constant.MakeInt64(int64(len(v.elems))), pos)}
			}
		case codeVal:
			out := combined(integer, joined(name+"(", u.code(v, pos), ")"), v)
			if isGoMap(v.t) {
				out.heap = u.heap + 1
				return []*foldValue{u.temporaryOf(out, true)}
			}
			return []*foldValue{out}
		}
	case "append":
		return []*foldValue{u.appended(f, x, args)}
	case "copy":
		out := u.temporary(integer, joined("copy(", u.code(args[0], pos), ", ", u.code(args[1], pos), ")"), false)
		u.changes()
		return []*foldValue{out}
	case "delete":
		if args[0].kind == nilVal && strictlyComparable(args[0].t.Underlying().(*types.Map).Key()) {
			return nil
		}
		k := u.convert(args[1], args[0].t.Underlying().(*types.Map).Key(), pos)
		write(joined("delete(", u.code(args[0], pos), ", ", u.code(k, pos), ")"))
		return nil
	case "clear":
		if args[0].kind != nilVal {
			write(joined("clear(", u.code(args[0], pos), ")"))
		}
		return nil
	case "panic":
		u.panics()
		return nil
	case "min", "max":
		t := types.Default(f.typeOf(x))
		code := codeOf(name + "(")
		for i, v := range args {
			if i != 0 {
				code = append(code, foldBit{s: ", "})
			}
			code = append(code, u.code(u.convert(v, t, pos), pos)...)
		}
		return []*foldValue{combined(t, append(code, foldBit{s: ")"}), args...)}
	}
	u.fail(pos, "a call of "+name+" that Vergo does not follow")
	return nil
}

func (u *unfolder) appended(f *foldFrame, x *ast.CallExpr, args []*foldValue) *foldValue {
	pos := x.Pos()
	t := f.typeOf(x)
	elem := t.Underlying().(*types.Slice).Elem()
	base, rest := args[0], args[1:]
	if x.Ellipsis.IsValid() {
		if base.kind == listVal || rest[0].kind == listVal {
			var elems []*foldValue
			switch rest[0].kind {
			case listVal:
				elems = rest[0].elems
			case nilVal:
			default:
				u.fail(pos, "a list of pointers or functions from an unknown place")
			}
			return u.grow(t, base, elems, pos)
		}
		out := u.temporary(t, joined("append(", u.code(base, pos), ", ", u.code(rest[0], pos), "...)"), false)
		u.changes()
		return out
	}
	unwritten := base.kind == listVal
	for i, v := range rest {
		rest[i] = u.convert(v, elem, pos)
		unwritten = unwritten || !rest[i].written()
	}
	if unwritten {
		return u.grow(t, base, rest, pos)
	}
	code := joined("append(", u.code(base, pos))
	for _, v := range rest {
		code = append(append(code, foldBit{s: ", "}), u.code(v, pos)...)
	}
	out := u.temporary(t, append(code, foldBit{s: ")"}), false)
	u.changes()
	return out
}

// grow appends to a list that exists only here. The result of append can have
// room for more. A second append to it would then write to the same place.
func (u *unfolder) grow(t types.Type, base *foldValue, elems []*foldValue, pos token.Pos) *foldValue {
	if base.kind != listVal && base.kind != nilVal {
		u.fail(pos, "a list of pointers or functions from an unknown place")
	}
	if len(elems) == 0 {
		c := *base
		c.t = t
		return &c
	}
	if base.cell != nil {
		if u.st.vals[base.cell] != nil {
			u.fail(pos, "two calls of append for one list")
		}
		u.st.vals[base.cell] = u.truth(true)
	}
	out := u.listOf(t, append(slices.Clone(base.elems), elems...), pos)
	out.cell = &foldCell{name: u.fresh("room"), t: types.Typ[types.Bool]}
	return out
}
