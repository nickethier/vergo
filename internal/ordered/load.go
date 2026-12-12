// Package ordered checks two signed-index scan forms over stable uint64 slices.
package ordered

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

// Program describes either an adjacent comparison descending from len(xs)-1
// or a paired range scan from zero. The loader checks every instruction and
// edge implementing those recurrences. The IR retains comparisons, operand
// order and returned literals, including variants with incorrect semantics.
type Program struct {
	Package, Function, Result                 string
	Bits                                      int
	Comparator                                string
	ReverseArgs                               bool
	LoopTest, EndTest, ReturnTest, LengthTest string
	Early, Final, Short                       int
}

func Load(dir, pkg, fn string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pkg)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 || len(ps[0].Errors) > 0 || ps[0].IllTyped || ps[0].TypesSizes == nil {
		return nil, fmt.Errorf("expected one well-typed package")
	}
	_, src := ssautil.Packages(ps, 0)
	src[0].Build()
	f := src[0].Func(fn)
	if f == nil || len(f.Blocks) == 0 {
		return nil, fmt.Errorf("missing package function %q", fn)
	}
	p := &Program{Package: ps[0].PkgPath, Function: fn, Bits: int(ps[0].TypesSizes.Sizeof(types.Typ[types.Int]) * 8)}
	if err = p.lower(f); err != nil {
		return nil, fmt.Errorf("%s.%s: %w", p.Package, fn, err)
	}
	return p, validate(p)
}

func validate(p *Program) error {
	if p == nil || p.Bits != 32 && p.Bits != 64 {
		return fmt.Errorf("invalid target width")
	}
	switch p.Result {
	case "bool":
		if p.Comparator != "cmp.Less" || p.LoopTest != ">" || p.EndTest != "" || p.ReturnTest != "" || p.LengthTest != "" || p.Short != 0 || p.Early < 0 || p.Early > 1 || p.Final < 0 || p.Final > 1 {
			return fmt.Errorf("invalid descending scan")
		}
	case "int":
		if p.Comparator != "cmp.Compare" {
			return fmt.Errorf("expected cmp.Compare")
		}
		for _, op := range []string{p.LoopTest, p.EndTest, p.ReturnTest, p.LengthTest} {
			switch op {
			case "<", "<=", ">", ">=", "!=", "==":
			default:
				return fmt.Errorf("invalid guard %q", op)
			}
		}
		for _, value := range []int{p.Early, p.Final, p.Short} {
			if value < -1 || value > 1 {
				return fmt.Errorf("expected a three-way comparison result")
			}
		}
	default:
		return fmt.Errorf("unknown scan result %q", p.Result)
	}
	return nil
}

func (p *Program) lower(f *ssa.Function) error {
	sig := f.Signature
	u := types.Typ[types.Uint64]
	typ := types.NewSlice(u)
	var elem types.Type = u
	if n := sig.TypeParams().Len(); n != 0 {
		if n != 2 {
			return fmt.Errorf("expected a slice and element type parameter")
		}
		inst, err := types.Instantiate(nil, sig, []types.Type{typ, u}, true)
		if err != nil {
			return err
		}
		elem = sig.TypeParams().At(1)
		sig = inst.(*types.Signature)
	}
	if sig.Variadic() || sig.Recv() != nil || sig.Results().Len() != 1 {
		return fmt.Errorf("expected a single-result slice function")
	}
	for v := range sig.Params().Variables() {
		if !types.Identical(v.Type(), typ) {
			return fmt.Errorf("expected []uint64")
		}
	}
	switch {
	case len(f.Params) == 1 && types.Identical(sig.Results().At(0).Type(), types.Typ[types.Bool]):
		p.Result = "bool"
		return p.descending(f, elem)
	case len(f.Params) == 2 && types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]):
		p.Result = "int"
		return p.paired(f, elem)
	default:
		return fmt.Errorf("unsupported scan signature")
	}
}

func edge(phi *ssa.Phi, b *ssa.BasicBlock) ssa.Value {
	j := slices.Index(phi.Block().Preds, b)
	if j < 0 {
		return nil
	}
	return phi.Edges[j]
}
func literal(v ssa.Value, n int64) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.Int && constant.Compare(c.Value, token.EQL, constant.MakeInt64(n))
}
func returns(b *ssa.BasicBlock) ssa.Value {
	if len(b.Instrs) != 1 {
		return nil
	}
	if ret, ok := b.Instrs[0].(*ssa.Return); ok && len(ret.Results) == 1 {
		return ret.Results[0]
	}
	return nil
}
func result(b *ssa.BasicBlock, kind string) (int, error) {
	c, ok := returns(b).(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, fmt.Errorf("expected literal return")
	}
	if kind == "bool" && c.Value.Kind() == constant.Bool {
		if constant.BoolVal(c.Value) {
			return 1, nil
		}
		return 0, nil
	}
	if kind == "int" && c.Value.Kind() == constant.Int {
		if n, ok := constant.Int64Val(c.Value); ok && n >= -1 && n <= 1 {
			return int(n), nil
		}
	}
	return 0, fmt.Errorf("unsupported %s return", kind)
}
func jump(b *ssa.BasicBlock) bool {
	_, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Jump)
	return ok && len(b.Succs) == 1
}
func branch(b *ssa.BasicBlock, v ssa.Value) bool {
	test, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	return ok && test.Cond == v && len(b.Succs) == 2
}
func length(inst ssa.Instruction, x ssa.Value) *ssa.Call {
	c, ok := inst.(*ssa.Call)
	if !ok || len(c.Call.Args) != 1 || c.Call.Args[0] != x {
		return nil
	}
	builtin, ok := c.Call.Value.(*ssa.Builtin)
	if !ok || builtin.Name() != "len" {
		return nil
	}
	return c
}
func fetch(b *ssa.BasicBlock, j int, x, i ssa.Value) *ssa.UnOp {
	addr, a := b.Instrs[j].(*ssa.IndexAddr)
	val, v := b.Instrs[j+1].(*ssa.UnOp)
	if !a || !v || addr.X != x || addr.Index != i || val.Op != token.MUL || val.X != addr {
		return nil
	}
	return val
}

// Require the actual generic function in cmp. A local function with the
// same name, a wrapper or a call using a different type cannot use its proof.
func (p *Program) bind(c *ssa.Call, elem types.Type, name string, x, y ssa.Value) error {
	f := c.Call.StaticCallee()
	if f == nil || len(f.TypeArgs()) != 1 || !types.Identical(f.TypeArgs()[0], elem) {
		return fmt.Errorf("expected direct specialized comparison")
	}
	orig := f.Origin()
	if orig == nil || orig.Pkg == nil || orig.Pkg.Pkg.Path() != "cmp" || orig.Name() != name || orig.Pkg.Func(name) != orig {
		return fmt.Errorf("expected cmp.%s", name)
	}
	args := c.Call.Args
	if len(args) != 2 {
		return fmt.Errorf("missing comparison arguments")
	}
	p.Comparator = "cmp." + name
	p.ReverseArgs = args[0] == y && args[1] == x
	if !p.ReverseArgs && (args[0] != x || args[1] != y) {
		return fmt.Errorf("unexpected comparison operands")
	}
	return nil
}

func (p *Program) descending(f *ssa.Function, elem types.Type) error {
	entry, x := f.Blocks[0], f.Params[0]
	if len(f.Blocks) != 6 || len(entry.Instrs) != 3 || !jump(entry) {
		return fmt.Errorf("unexpected descending preheader")
	}
	n := length(entry.Instrs[0], x)
	start, ok := entry.Instrs[1].(*ssa.BinOp)
	if n == nil || !ok || start.X != n || start.Op != token.SUB || !literal(start.Y, 1) {
		return fmt.Errorf("expected len(xs)-1")
	}
	head := entry.Succs[0]
	if len(head.Instrs) != 3 || len(head.Preds) != 2 {
		return fmt.Errorf("unexpected descending header")
	}
	i, a := head.Instrs[0].(*ssa.Phi)
	test, b := head.Instrs[1].(*ssa.BinOp)
	if !a || !b || edge(i, entry) != start || test.X != i || test.Op != token.GTR || !literal(test.Y, 0) || !branch(head, test) {
		return fmt.Errorf("expected positive descending index")
	}
	p.LoopTest = test.Op.String()
	body, done := head.Succs[0], head.Succs[1]
	if len(body.Instrs) != 7 {
		return fmt.Errorf("expected adjacent reads")
	}
	prev, ok := body.Instrs[2].(*ssa.BinOp)
	if !ok || prev.X != i || prev.Op != token.SUB || !literal(prev.Y, 1) {
		return fmt.Errorf("expected previous element")
	}
	first, second := fetch(body, 0, x, i), fetch(body, 3, x, prev)
	less, ok := body.Instrs[5].(*ssa.Call)
	if first == nil || second == nil || !ok || !branch(body, less) {
		return fmt.Errorf("expected adjacent comparison")
	}
	if err := p.bind(less, elem, "Less", first, second); err != nil {
		return err
	}
	early, back := body.Succs[0], body.Succs[1]
	if len(back.Instrs) != 2 || !jump(back) || back.Succs[0] != head {
		return fmt.Errorf("unexpected descending back edge")
	}
	dec, ok := back.Instrs[0].(*ssa.BinOp)
	if !ok || dec.X != i || dec.Op != token.SUB || !literal(dec.Y, 1) || edge(i, back) != dec {
		return fmt.Errorf("expected unit decrement")
	}
	var err error
	if p.Early, err = result(early, p.Result); err != nil {
		return err
	}
	p.Final, err = result(done, p.Result)
	return err
}

func (p *Program) paired(f *ssa.Function, elem types.Type) error {
	entry, x, y := f.Blocks[0], f.Params[0], f.Params[1]
	if len(f.Blocks) != 9 || len(entry.Instrs) != 2 || !jump(entry) {
		return fmt.Errorf("unexpected paired preheader")
	}
	n := length(entry.Instrs[0], x)
	head := entry.Succs[0]
	if n == nil || len(head.Instrs) != 4 || len(head.Preds) != 2 {
		return fmt.Errorf("expected range header")
	}
	prior, a := head.Instrs[0].(*ssa.Phi)
	inc, b := head.Instrs[1].(*ssa.BinOp)
	guard, c := head.Instrs[2].(*ssa.BinOp)
	if !a || !b || !c || !literal(edge(prior, entry), -1) || inc.X != prior || inc.Op != token.ADD || !literal(inc.Y, 1) || guard.X != inc || guard.Y != n || !branch(head, guard) {
		return fmt.Errorf("invalid range recurrence")
	}
	p.LoopTest = guard.Op.String()
	body, done := head.Succs[0], head.Succs[1]
	if len(body.Instrs) != 5 || len(done.Instrs) != 4 {
		return fmt.Errorf("unexpected range body or exit")
	}
	first, m := fetch(body, 0, x, inc), length(body.Instrs[2], y)
	end, ok := body.Instrs[3].(*ssa.BinOp)
	if first == nil || m == nil || !ok || end.X != inc || end.Y != m || !branch(body, end) {
		return fmt.Errorf("expected first read and second length guard")
	}
	p.EndTest = end.Op.String()
	early, compare := body.Succs[0], body.Succs[1]
	if len(compare.Instrs) != 5 || edge(prior, compare) != inc {
		return fmt.Errorf("unexpected paired back edge")
	}
	second := fetch(compare, 0, y, inc)
	call, ok := compare.Instrs[2].(*ssa.Call)
	ret, cond := compare.Instrs[3].(*ssa.BinOp)
	if second == nil || !ok || !cond || ret.X != call || !literal(ret.Y, 0) || !branch(compare, ret) || returns(compare.Succs[0]) != call || compare.Succs[1] != head {
		return fmt.Errorf("expected comparison with zero and direct return")
	}
	p.ReturnTest = ret.Op.String()
	if err := p.bind(call, elem, "Compare", first, second); err != nil {
		return err
	}
	nx, ny := length(done.Instrs[0], x), length(done.Instrs[1], y)
	shorter, ok := done.Instrs[2].(*ssa.BinOp)
	if nx == nil || ny == nil || !ok || shorter.X != nx || shorter.Y != ny || !branch(done, shorter) {
		return fmt.Errorf("expected length comparison")
	}
	p.LengthTest = shorter.Op.String()
	var err error
	if p.Early, err = result(early, p.Result); err != nil {
		return err
	}
	if p.Short, err = result(done.Succs[0], p.Result); err != nil {
		return err
	}
	p.Final, err = result(done.Succs[1], p.Result)
	return err
}
