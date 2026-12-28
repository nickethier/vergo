package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// A function can return a value of the program's own type as an error. The
// interface is then never nil, even around a nil pointer, so the model of the
// error is true. It says nothing about the value.
//
// internal/strconv returns named integers instead, and its callers compare them.
// Inside a unit, Vergo keeps such an error as the integer, with 0 for nil. That
// is exact, because every error of the function is nil or a constant that is not
// zero. An error that reaches the caller of the unit is a plain flag again.

// errorBox reports whether v turns a value into an error.
func errorBox(v ssa.Value) (*ssa.MakeInterface, bool) {
	x, ok := v.(*ssa.MakeInterface)
	return x, ok && isError(x.Type())
}

// onlyError reports whether v is used only as an error.
func onlyError(v ssa.Value) bool {
	for _, ref := range *v.Referrers() {
		x, ok := ref.(ssa.Value)
		if !ok {
			return false
		}
		if _, ok := errorBox(x); !ok {
			return false
		}
	}
	return len(*v.Referrers()) != 0
}

// errorStructs returns the instructions that make and fill structs which only
// become errors. Nothing reads such a struct, so filling it has no effect that
// the model could describe, and it cannot panic. It leaves out a struct whose
// contents answer a question about the error.
func (g *graph) errorStructs(f *ssa.Function) map[ssa.Instruction]bool {
	out := map[ssa.Instruction]bool{}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.Alloc)
			if !ok || structPointer(a.Type()) == nil || g.keepsError(a.Type()) {
				continue
			}
			parts, boxed := []ssa.Instruction{a}, false
			for _, ref := range *a.Referrers() {
				if x, ok := ref.(ssa.Value); ok {
					if _, ok := errorBox(x); ok {
						boxed = true
						continue
					}
				}
				if parts = fills(ref, a, parts); parts == nil {
					break
				}
			}
			if !boxed {
				continue
			}
			for _, p := range parts {
				out[p] = true
			}
		}
	}
	return out
}

// fills adds ref to parts if it only writes to addr or to a field there. It
// returns nil otherwise.
func fills(ref ssa.Instruction, addr ssa.Value, parts []ssa.Instruction) []ssa.Instruction {
	switch x := ref.(type) {
	case *ssa.Store:
		if x.Addr != addr {
			return nil
		}
	case *ssa.FieldAddr:
		for _, use := range *x.Referrers() {
			if parts = fills(use, x, parts); parts == nil {
				return nil
			}
		}
	default:
		return nil
	}
	return append(parts, ref)
}

// errorPart skips an instruction that only fills an error. The operands were
// lowered where they are computed, so their checks stay in the model.
func (l *lowering) errorPart(env bindings, inst ssa.Instruction) (bool, error) {
	if !l.errorStructs[inst] {
		return false, nil
	}
	if s, ok := inst.(*ssa.Store); ok {
		switch s.Val.(type) {
		case *ssa.Const, *ssa.Function, *ssa.Parameter:
		default:
			if !l.messageInput(env, s.Val) {
				return false, l.fail(s, "field of an error that has no model")
			}
		}
	}
	return true, nil
}

// boxError lowers the conversion of a value to an error.
func (l *lowering) boxError(env bindings, v *ssa.MakeInterface) error {
	if code := l.errorCode(v); code != nil {
		env[v] = &Expr{Op: "const", Type: primitive(code), Value: v.X.(*ssa.Const).Value.ExactString()}
		return nil
	}
	known := l.value(env, v.X) != nil || newStruct(v.X)
	switch x := v.X.(type) {
	case *ssa.Const, *ssa.Parameter:
		known = true
	case *ssa.Alloc:
		known = l.errorStructs[x]
	}
	if !known {
		return l.fail(v, "error made from a value that has no model")
	}
	env[v] = &Expr{Op: "const", Type: errorFlag, Value: "true"}
	return nil
}

// errorCode returns the named integer type whose constants are the only
// non-nil errors that v can hold, or nil.
func (l *lowering) errorCode(v ssa.Value) types.Type {
	if !isError(v.Type()) || l.f.Signature.TypeParams().Len() != 0 {
		return nil
	}
	if t, ok := l.codes[v]; ok {
		return t
	}
	if l.codes == nil {
		l.codes = map[ssa.Value]types.Type{}
	}
	t, _ := l.graph.errorCode(v, 0)
	l.codes[v] = t
	return t
}

// errorCode is the same for a value of any function. It also reports whether v
// is always nil, which goes with every type.
func (g *graph) errorCode(v ssa.Value, depth int) (code types.Type, null bool) {
	if depth > 16 {
		return nil, false
	}
	switch v := v.(type) {
	case *ssa.Const:
		return nil, v.IsNil()
	case *ssa.Parameter:
		if depth == 0 { // resultCode must not depend on the caller.
			return g.codeParams[v], false
		}
	case *ssa.MakeInterface:
		c, ok := v.X.(*ssa.Const)
		named, isNamed := types.Unalias(v.X.Type()).(*types.Named)
		if ok && isNamed && (!g.keepsError(named) || g.keepsCode(named)) && c.Value != nil && c.Value.Kind() == constant.Int && constant.Sign(c.Value) != 0 && number(primitive(named)) {
			return named, false
		}
	case *ssa.Phi:
		for _, p := range v.Block().Preds {
			if v.Block().Dominates(p) {
				return nil, false // The slot of a loop holds a flag.
			}
		}
		return g.sameCode(v.Edges, depth)
	case *ssa.Call, *ssa.Extract:
		if c, i := resultOf(v); c != nil && c.Call.StaticCallee() != nil {
			return g.resultCode(c.Call.StaticCallee(), i, depth), false
		}
	}
	return nil, false
}

func (g *graph) sameCode(vs []ssa.Value, depth int) (types.Type, bool) {
	var found types.Type
	for _, v := range vs {
		code, null := g.errorCode(v, depth+1)
		if null {
			continue
		}
		if code == nil || found != nil && !types.Identical(found, code) {
			return nil, false
		}
		found = code
	}
	return found, found == nil
}

// resultCode returns the type of the errors that result i of f can be, if f
// returns them as integers to a caller in the same unit.
func (g *graph) resultCode(f *ssa.Function, i, depth int) types.Type {
	sig := f.Signature
	if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" || sig.Recv() != nil || sig.TypeParams().Len() != 0 || i >= sig.Results().Len() || !isError(sig.Results().At(i).Type()) {
		return nil
	}
	for v := range sig.Results().Variables() {
		if structPointer(v.Type()) != nil {
			return nil // nil_results.go needs the flag.
		}
	}
	buildPackage(f.Pkg)
	if f.Recover != nil {
		return nil
	}
	var results []ssa.Value
	for _, b := range f.Blocks {
		if len(b.Instrs) == 0 {
			return nil
		}
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			results = append(results, ret.Results[i])
		}
	}
	code, _ := g.sameCode(results, depth)
	return code
}

// returnsCodes reports whether f, or a function that it calls, returns errors
// as integers. The number parsers of strconv do. Their models are much smaller
// for the constant base and size that most calls give.
func (g *graph) returnsCodes(f *ssa.Function) bool {
	if done, ok := g.errors.codes[f]; ok {
		return done
	}
	found := false
	if f.Pkg != nil {
		buildPackage(f.Pkg)
	}
	check := func(f *ssa.Function) {
		for i := range f.Signature.Results().Len() {
			found = found || g.resultCode(f, i, 0) != nil
		}
	}
	check(f)
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok && c.Call.StaticCallee() != nil {
				check(c.Call.StaticCallee())
			}
		}
	}
	g.errors.codes[f] = found
	return found
}

// codeValue returns the integer for v, an error that has a code or is nil.
func (l *lowering) codeValue(env bindings, v ssa.Value, code types.Type) *Expr {
	if nilConstant(v) {
		return &Expr{Op: "const", Type: primitive(code), Value: "0"}
	}
	if env[v] == nil || env[v].Type != primitive(code) {
		return nil
	}
	return env[v]
}

// codeFlag is the plain model of an error with a code.
func codeFlag(e *Expr) *Expr {
	if e == nil {
		return nil
	}
	if e.Op == "const" {
		return &Expr{Op: "const", Type: errorFlag, Value: fmt.Sprint(e.Value != "0")}
	}
	return &Expr{Op: "!=", Type: errorFlag, Args: []*Expr{e, {Op: "const", Type: e.Type, Value: "0"}}}
}

// codeTest compares two errors when one has a code and the other has a code of
// the same type or is nil.
func (l *lowering) codeTest(env bindings, v *ssa.BinOp) *Expr {
	if v.Op != token.EQL && v.Op != token.NEQ || !isError(v.X.Type()) || !isError(v.Y.Type()) {
		return nil
	}
	x, y := l.errorCode(v.X), l.errorCode(v.Y)
	code := x
	switch {
	case x == nil && y == nil:
		return nil
	case x == nil:
		if code = y; !nilConstant(v.X) {
			return nil
		}
	case y == nil && !nilConstant(v.Y), y != nil && !types.Identical(x, y):
		return nil
	}
	a, b := l.codeValue(env, v.X, code), l.codeValue(env, v.Y, code)
	if a == nil || b == nil {
		return nil
	}
	return &Expr{Op: v.Op.String(), Type: "bool", Args: []*Expr{a, b}}
}
