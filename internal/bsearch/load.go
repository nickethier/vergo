// Package bsearch lowers two-index partition searches with a guarded
// short-circuit membership result, specialized to []uint64 and uint64.
package bsearch

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Program is a restricted loop IR. The fixed operations are verified when
// loading: initial (0,len), unsigned shift of wrapped sum, two back edges
// (mid+Advance,hi)/(lo,mid), and return (lo, guard && (eq || nan && nan)).
// Shift is positive, so converting the shifted word back to int is exact.
type Program struct {
	Package, Function                     string
	Bits                                  int
	LoopTest, ExitTest, Equality, NaNTest string
	Comparator, NaNHelper                 string
	ReverseArgs                           bool
	Shift, Advance                        uint64
}

func Load(dir, pkg, fn string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pkg)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 || ps[0].IllTyped || len(ps[0].Errors) != 0 || ps[0].TypesSizes == nil {
		return nil, fmt.Errorf("expected one well-typed package")
	}
	_, src := ssautil.Packages(ps, 0)
	src[0].Build()
	f := src[0].Func(fn)
	if f == nil {
		return nil, fmt.Errorf("no package function %q", fn)
	}
	p := &Program{Package: ps[0].PkgPath, Function: fn, Bits: int(ps[0].TypesSizes.Sizeof(types.Typ[types.Int]) * 8)}
	if err := p.lower(f); err != nil {
		return nil, fmt.Errorf("%s.%s: %w", p.Package, fn, err)
	}
	return p, validate(p)
}

func validate(p *Program) error {
	if p == nil || (p.Bits != 32 && p.Bits != 64) || p.Shift == 0 || p.Shift >= uint64(p.Bits) || p.Advance >= uint64(1)<<(p.Bits-1) || p.Comparator != "cmp.Less" || p.NaNHelper == "" {
		return fmt.Errorf("invalid search metadata")
	}
	for _, op := range []string{p.LoopTest, p.ExitTest, p.Equality, p.NaNTest} {
		switch op {
		case "<", "<=", ">", ">=", "==", "!=":
		default:
			return fmt.Errorf("unsupported comparison %q", op)
		}
	}
	return nil
}

func num(v ssa.Value) (uint64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Uint64Val(c.Value)
}
func truth(v ssa.Value, b bool) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.Bool && constant.BoolVal(c.Value) == b
}
func incoming(phi *ssa.Phi, pred *ssa.BasicBlock) ssa.Value {
	i := slices.Index(phi.Block().Preds, pred)
	if i < 0 {
		return nil
	}
	return phi.Edges[i]
}
func test(b *ssa.BasicBlock, x ssa.Value) bool {
	br, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	return ok && br.Cond == x && len(b.Succs) == 2
}
func jump(b *ssa.BasicBlock) bool {
	_, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Jump)
	return ok && len(b.Succs) == 1
}
func read(b *ssa.BasicBlock, j int, x, i ssa.Value) *ssa.UnOp {
	addr, a := b.Instrs[j].(*ssa.IndexAddr)
	load, l := b.Instrs[j+1].(*ssa.UnOp)
	if !a || !l || addr.X != x || addr.Index != i || load.Op != token.MUL || load.X != addr {
		return nil
	}
	return load
}

// The SSA on a generic origin uses its formal parameter E; a concrete
// caller must instead use the exact type argument uint64.
func origin(c *ssa.Call, elem types.Type) *ssa.Function {
	f := c.Call.StaticCallee()
	if f == nil || len(f.TypeArgs()) != 1 || !types.Identical(f.TypeArgs()[0], elem) {
		return nil
	}
	return f.Origin()
}

func (p *Program) lower(f *ssa.Function) error {
	sig := f.Signature
	elem := types.Type(types.Typ[types.Uint64])
	if sig.TypeParams().Len() != 0 {
		if sig.TypeParams().Len() != 2 {
			return fmt.Errorf("expected two type arguments")
		}
		inst, err := types.Instantiate(nil, sig, []types.Type{types.NewSlice(elem), elem}, true)
		if err != nil {
			return err
		}
		elem = sig.TypeParams().At(1)
		sig = inst.(*types.Signature)
	}
	if sig.Variadic() || sig.Recv() != nil || len(f.Params) != 2 || sig.Results().Len() != 2 ||
		!types.Identical(sig.Params().At(0).Type(), types.NewSlice(types.Typ[types.Uint64])) ||
		!types.Identical(sig.Params().At(1).Type(), types.Typ[types.Uint64]) ||
		!types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]) ||
		!types.Identical(sig.Results().At(1).Type(), types.Typ[types.Bool]) {
		return fmt.Errorf("expected ([]uint64, uint64) (int, bool)")
	}
	xs, key := f.Params[0], f.Params[1]
	if len(f.Blocks) != 12 {
		return fmt.Errorf("expected partition loop and short-circuit tuple return")
	}
	entry := f.Blocks[0]
	if len(entry.Instrs) != 2 || !jump(entry) {
		return fmt.Errorf("unexpected preheader")
	}
	length, ok := entry.Instrs[0].(*ssa.Call)
	if !ok {
		return fmt.Errorf("expected slice length")
	}
	builtin, ok := length.Call.Value.(*ssa.Builtin)
	if !ok || builtin.Name() != "len" || len(length.Call.Args) != 1 || length.Call.Args[0] != xs {
		return fmt.Errorf("invalid slice length")
	}
	h := entry.Succs[0]
	if len(h.Instrs) != 4 || len(h.Preds) != 3 {
		return fmt.Errorf("expected two index phis")
	}
	lo, a := h.Instrs[0].(*ssa.Phi)
	hi, b := h.Instrs[1].(*ssa.Phi)
	guard, c := h.Instrs[2].(*ssa.BinOp)
	if !a || !b || !c || !test(h, guard) {
		return fmt.Errorf("invalid loop guard")
	}
	if incoming(lo, entry) == length {
		lo, hi = hi, lo
	}
	if z, ok := num(incoming(lo, entry)); !ok || z != 0 || incoming(hi, entry) != length || guard.X != lo || guard.Y != hi {
		return fmt.Errorf("expected zero and length initial bounds")
	}
	p.LoopTest = guard.Op.String()
	body, exit := h.Succs[0], h.Succs[1]
	if len(body.Instrs) != 8 {
		return fmt.Errorf("unexpected midpoint block")
	}
	sum, a := body.Instrs[0].(*ssa.BinOp)
	word, b := body.Instrs[1].(*ssa.Convert)
	shift, c := body.Instrs[2].(*ssa.BinOp)
	mid, d := body.Instrs[3].(*ssa.Convert)
	if !a || !b || !c || !d || sum.Op != token.ADD || sum.X != lo || sum.Y != hi || word.X != sum || !types.Identical(word.Type(), types.Typ[types.Uint]) || shift.X != word || shift.Op != token.SHR || mid.X != shift || !types.Identical(mid.Type(), types.Typ[types.Int]) {
		return fmt.Errorf("expected int(uint(lo+hi)>>constant)")
	}
	if p.Shift, ok = num(shift.Y); !ok {
		return fmt.Errorf("expected constant shift")
	}
	item := read(body, 4, xs, mid)
	less, ok := body.Instrs[6].(*ssa.Call)
	if !ok || item == nil || !test(body, less) || len(less.Call.Args) != 2 {
		return fmt.Errorf("expected direct comparison of midpoint read")
	}
	cmp := origin(less, elem)
	if cmp == nil || cmp.Pkg == nil || cmp.Pkg.Pkg.Path() != "cmp" || cmp.Name() != "Less" || cmp.Pkg.Func("Less") != cmp {
		return fmt.Errorf("comparison must call cmp.Less on specialized elements")
	}
	p.Comparator = cmp.Pkg.Pkg.Path() + "." + cmp.Name()
	args := less.Call.Args
	p.ReverseArgs = args[0] == key && args[1] == item
	if !p.ReverseArgs && (args[0] != item || args[1] != key) {
		return fmt.Errorf("invalid comparison arguments")
	}
	l, r := body.Succs[0], body.Succs[1]
	if len(l.Instrs) != 2 || len(r.Instrs) != 1 || !jump(l) || !jump(r) || l.Succs[0] != h || r.Succs[0] != h {
		return fmt.Errorf("unexpected back edges")
	}
	add, ok := l.Instrs[0].(*ssa.BinOp)
	if !ok || add.Op != token.ADD || add.X != mid || incoming(lo, l) != add || incoming(hi, l) != hi || incoming(lo, r) != lo || incoming(hi, r) != mid {
		return fmt.Errorf("unsupported index recurrence")
	}
	if p.Advance, ok = num(add.Y); !ok {
		return fmt.Errorf("expected constant index advance")
	}
	return p.lowerExit(f, elem, exit, lo, length)
}

func (p *Program) lowerExit(f *ssa.Function, elem types.Type, exit *ssa.BasicBlock, lo, length ssa.Value) error {
	xs, key := f.Params[0], f.Params[1]
	if len(exit.Instrs) != 2 {
		return fmt.Errorf("missing final bounds test")
	}
	g, ok := exit.Instrs[0].(*ssa.BinOp)
	if !ok || g.X != lo || g.Y != length || !test(exit, g) {
		return fmt.Errorf("unexpected membership guard")
	}
	p.ExitTest = g.Op.String()
	eq, ret := exit.Succs[0], exit.Succs[1]
	if len(eq.Instrs) != 4 || len(ret.Instrs) != 2 {
		return fmt.Errorf("unexpected final read or tuple")
	}
	value := read(eq, 0, xs, lo)
	same, ok := eq.Instrs[2].(*ssa.BinOp)
	if !ok || value == nil || same.X != value || same.Y != key || !test(eq, same) {
		return fmt.Errorf("unexpected equality on final read")
	}
	p.Equality = same.Op.String()
	or, nan := eq.Succs[0], eq.Succs[1]
	if len(nan.Instrs) != 4 || len(or.Instrs) != 2 || !jump(or) || or.Succs[0] != ret {
		return fmt.Errorf("unexpected disjunction")
	}
	value = read(nan, 0, xs, lo)
	left, ok := nan.Instrs[2].(*ssa.Call)
	if !ok || value == nil || !test(nan, left) || len(left.Call.Args) != 1 || left.Call.Args[0] != value {
		return fmt.Errorf("invalid second final read")
	}
	right, and := nan.Succs[0], nan.Succs[1]
	if len(right.Instrs) != 2 || !jump(right) || right.Succs[0] != and || len(and.Instrs) != 2 || !jump(and) || and.Succs[0] != or {
		return fmt.Errorf("unexpected NaN conjunction")
	}
	call, ok := right.Instrs[0].(*ssa.Call)
	helper := origin(left, elem)
	if !ok || len(call.Call.Args) != 1 || call.Call.Args[0] != key || helper == nil || helper.Pkg != f.Pkg || helper != origin(call, elem) || len(helper.Params) != 1 || len(helper.Blocks) != 1 || len(helper.Blocks[0].Instrs) != 2 {
		return fmt.Errorf("unsupported NaN helper")
	}
	cmp, a := helper.Blocks[0].Instrs[0].(*ssa.BinOp)
	out, b := helper.Blocks[0].Instrs[1].(*ssa.Return)
	if !a || !b || cmp.X != helper.Params[0] || cmp.Y != helper.Params[0] || len(out.Results) != 1 || out.Results[0] != cmp {
		return fmt.Errorf("expected self-comparison helper")
	}
	p.NaNTest = cmp.Op.String()
	p.NaNHelper = helper.Name()
	both, a := and.Instrs[0].(*ssa.Phi)
	either, b := or.Instrs[0].(*ssa.Phi)
	found, c := ret.Instrs[0].(*ssa.Phi)
	pair, d := ret.Instrs[1].(*ssa.Return)
	if !a || !b || !c || !d || !truth(incoming(both, nan), false) || incoming(both, right) != call || !truth(incoming(either, eq), true) || incoming(either, and) != both || !truth(incoming(found, exit), false) || incoming(found, or) != either || pair.Results[0] != lo || pair.Results[1] != found {
		return fmt.Errorf("unexpected short-circuit phi or result")
	}
	return nil
}
