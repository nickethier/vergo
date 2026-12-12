package scan

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Load specializes the selected function to []uint64 and uint64, then
// lowers its control flow. No source names participate in lowering.
func Load(dir, pattern, name string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pattern)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 {
		return nil, fmt.Errorf("%q: expected exactly one package", pattern)
	}
	p := ps[0]
	if len(p.Errors) > 0 {
		return nil, p.Errors[0]
	}
	if p.IllTyped || p.Types == nil || p.TypesSizes == nil {
		return nil, fmt.Errorf("%s: missing type information", pattern)
	}
	_, src := ssautil.Packages(ps, 0)
	src[0].Build()
	f := src[0].Func(name)
	if f == nil {
		return nil, fmt.Errorf("%s: no function %q", pattern, name)
	}
	return lower(f, int(p.TypesSizes.Sizeof(types.Typ[types.Int])*8), true)
}

type loader struct {
	f          *ssa.Function
	p          *Program
	header     *ssa.BasicBlock
	index, acc *ssa.Phi
	increment  *ssa.BinOp // only for previous-index range phis
	values     map[ssa.Value]*Expr
	seen       map[*ssa.BasicBlock]bool
	allowCall  bool
}

func (l *loader) fail(i ssa.Instruction, reason string) error {
	pos := i.Pos()
	if !pos.IsValid() {
		pos = l.f.Pos()
	}
	p := l.f.Prog.Fset.PositionFor(pos, false)
	return fmt.Errorf("%s:%d:%d: %s: %s", filepath.Base(p.Filename), p.Line, p.Column, reason, i)
}

func lower(f *ssa.Function, bits int, allowCall bool) (*Program, error) {
	sig := f.Signature
	if len(f.Blocks) == 0 || f.Pkg == nil || f.Parent() != nil || sig.Recv() != nil || sig.Variadic() || sig.Results().Len() != 1 {
		return nil, fmt.Errorf("%s: expected a package function returning one value", f)
	}
	u := types.Typ[types.Uint64]
	if n := sig.TypeParams().Len(); n != 0 {
		if n != 2 {
			return nil, fmt.Errorf("%s: unsupported generic signature", f)
		}
		inst, err := types.Instantiate(nil, sig, []types.Type{types.NewSlice(u), u}, true)
		if err != nil {
			return nil, err
		}
		sig = inst.(*types.Signature)
	}
	p := &Program{Bits: bits, Function: f.Name(), Package: f.Pkg.Pkg.Path(), Result: types.Unalias(sig.Results().At(0).Type()).String()}
	l := &loader{f: f, p: p, values: make(map[ssa.Value]*Expr), seen: make(map[*ssa.BasicBlock]bool), allowCall: allowCall}
	for i, v := range f.Params {
		t := types.Unalias(sig.Params().At(i).Type())
		switch {
		case types.Identical(t, types.NewSlice(u)):
			p.Inputs = append(p.Inputs, "[]uint64")
		case types.Identical(t, u):
			p.Inputs = append(p.Inputs, "uint64")
			l.values[v] = &Expr{Kind: "key", Type: "uint64", Arg: i}
		default:
			return nil, fmt.Errorf("%s: unsupported parameter %s", f, t)
		}
	}
	if err := l.findHeader(); err != nil {
		return nil, err
	}
	var err error
	p.Entry, err = l.block(f.Blocks[0])
	if err != nil {
		return nil, err
	}
	if l.header != nil {
		p.Step, err = l.block(l.header)
		if err != nil {
			return nil, err
		}
	}
	if len(l.seen) != len(f.Blocks) {
		return nil, fmt.Errorf("%s: unsupported disconnected blocks", f)
	}
	if err = Validate(p); err != nil {
		return nil, err
	}
	return p, nil
}

func integer(n string) *Expr { return &Expr{Kind: "const", Type: "int", Value: n} }

// A back edge targets a dominator. Require a single natural loop with
// exactly one incoming edge from outside it.
func (l *loader) findHeader() error {
	for _, b := range l.f.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) {
				if l.header != nil && l.header != s {
					return l.fail(b.Instrs[len(b.Instrs)-1], "multiple loop headers")
				}
				l.header = s
			}
		}
	}
	h := l.header
	if h == nil {
		return nil
	}
	pre := -1
	for i, b := range h.Preds {
		if !h.Dominates(b) {
			if pre != -1 {
				return l.fail(h.Instrs[0], "multiple loop entry edges")
			}
			pre = i
		}
	}
	if pre < 0 {
		return l.fail(h.Instrs[0], "no loop entry")
	}
	for _, inst := range h.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		if types.Identical(phi.Type(), types.Typ[types.Int]) {
			if l.index != nil {
				return l.fail(phi, "multiple index slots")
			}
			l.index = phi
			// The SSA range idiom carries -1, then adds one at the header.
			// Eliminate the old phi only when it is never observed otherwise.
			if c := l.value(phi.Edges[pre]); c != nil && c.Kind == "const" && c.Value == "-1" {
				refs := phi.Referrers()
				if refs == nil || len(*refs) != 1 {
					return l.fail(phi, "observed previous index")
				}
				inc, ok := (*refs)[0].(*ssa.BinOp)
				if !ok || inc.Block() != h || inc.Op != token.ADD || inc.X != phi {
					return l.fail(phi, "unsupported preceding index")
				}
				one := l.value(inc.Y)
				if one == nil || one.Kind != "const" || one.Value != "1" {
					return l.fail(inc, "expected unit stride")
				}
				for i, e := range phi.Edges {
					if i != pre && e != inc {
						return l.fail(phi, "unexpected range recurrence")
					}
				}
				l.increment = inc
				l.values[inc] = &Expr{Kind: "i", Type: "int"}
			} else {
				l.values[phi] = &Expr{Kind: "i", Type: "int"}
			}
		} else {
			if l.acc != nil {
				return l.fail(phi, "multiple accumulators")
			}
			l.acc = phi
			l.values[phi] = &Expr{Kind: "acc", Type: "uint64"}
		}
	}
	if l.index == nil {
		return l.fail(h.Instrs[0], "missing int induction variable")
	}
	return nil
}

func (l *loader) value(v ssa.Value) *Expr {
	if x := l.values[v]; x != nil {
		return x
	}
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return nil
	}
	t := types.Unalias(v.Type())
	if t == types.Typ[types.Int] || t == types.Typ[types.Uint64] || t == types.Typ[types.Bool] {
		return &Expr{Kind: "const", Type: t.String(), Value: c.Value.ExactString()}
	}
	return nil
}

func (l *loader) slice(v ssa.Value) int {
	for i, p := range l.f.Params {
		if p == v && l.p.Inputs[i] == "[]uint64" {
			return i
		}
	}
	return -1
}

func (l *loader) edge(from, to *ssa.BasicBlock) (*Node, error) {
	if to != l.header {
		return l.block(to)
	}
	pred := slices.Index(to.Preds, from)
	n := &Node{Kind: "next"}
	if l.increment != nil {
		n.I = integer("0")
		if to.Dominates(from) {
			n.I = &Expr{Kind: "+", Type: "int", X: l.values[l.increment], Y: integer("1")}
		}
	} else {
		n.I = l.value(l.index.Edges[pred])
	}
	if l.acc != nil {
		n.Acc = l.value(l.acc.Edges[pred])
	}
	if n.I == nil || l.acc != nil && n.Acc == nil {
		return nil, l.fail(l.index, "unresolved phi input")
	}
	return n, nil
}

func (l *loader) call(c *ssa.Call) (*Expr, error) {
	args := c.Call.Args
	if b, ok := c.Call.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "len":
			if len(args) == 1 && l.slice(args[0]) >= 0 {
				return &Expr{Kind: "len", Type: "int", Arg: l.slice(args[0])}, nil
			}
		case "min", "max":
			if len(args) == 2 && l.value(args[0]) != nil && l.value(args[1]) != nil {
				return &Expr{Kind: b.Name(), Type: "uint64", X: l.value(args[0]), Y: l.value(args[1])}, nil
			}
		}
		return nil, l.fail(c, "unsupported builtin")
	}
	f := c.Call.StaticCallee()
	if !l.allowCall || l.header != nil || l.p.Callee != nil || f == nil || len(args) != len(l.f.Params) {
		return nil, l.fail(c, "expected one direct call outside a loop")
	}
	for i, v := range args {
		if v != l.f.Params[i] {
			return nil, l.fail(c, "callee arguments must be forwarded in order")
		}
	}
	if orig := f.Origin(); orig != nil {
		for i, t := range f.TypeArgs() {
			params := l.f.Signature.TypeParams()
			if i < params.Len() && types.Identical(t, params.At(i)) {
				continue
			}
			if i == 0 && types.Identical(t, types.NewSlice(types.Typ[types.Uint64])) || i == 1 && types.Identical(t, types.Typ[types.Uint64]) {
				continue
			}
			return nil, l.fail(c, "unresolved type argument")
		}
		f = orig
	}
	if f.Pkg != l.f.Pkg || f == l.f {
		return nil, l.fail(c, "expected a distinct same-package callee")
	}
	callee, err := lower(f, l.p.Bits, false)
	if err != nil {
		return nil, err
	}
	l.p.Callee = callee
	return &Expr{Kind: "call", Type: callee.Result}, nil
}

// Re-expanding a partial expression is safe only once its first evaluation
// is preserved in the original block. Reject dead and deferred reads.
func ordered(pending []*Expr, roots ...*Expr) bool {
	seen := map[*Expr]bool{}
	var walk func(*Expr)
	walk = func(e *Expr) {
		if e == nil || seen[e] || len(pending) == 0 {
			return
		}
		seen[e] = true
		walk(e.X)
		walk(e.Y)
		if len(pending) > 0 && pending[0] == e {
			pending = pending[1:]
		}
	}
	for _, e := range roots {
		walk(e)
	}
	return len(pending) == 0
}

func (l *loader) block(b *ssa.BasicBlock) (*Node, error) {
	if l.seen[b] {
		return nil, l.fail(b.Instrs[0], "internal join or cycle")
	}
	l.seen[b] = true
	var pending []*Expr
	for j := 0; j < len(b.Instrs); j++ {
		inst := b.Instrs[j]
		switch v := inst.(type) {
		case *ssa.Phi:
			if v == l.index || v == l.acc {
				continue
			}
		case *ssa.IndexAddr:
			arg := l.slice(v.X)
			idx := l.value(v.Index)
			load, ok := b.Instrs[j+1].(*ssa.UnOp)
			if !ok || load.X != v || load.Op != token.MUL || arg < 0 || idx == nil {
				break
			}
			e := &Expr{Kind: "read", Type: "uint64", Arg: arg, X: idx}
			l.values[load] = e
			pending = append(pending, e)
			j++
			continue
		case *ssa.Call:
			e, err := l.call(v)
			if err != nil {
				return nil, err
			}
			l.values[v] = e
			if e.Kind == "call" {
				pending = append(pending, e)
			}
			continue
		case *ssa.BinOp:
			if v == l.increment {
				continue
			}
			x, y := l.value(v.X), l.value(v.Y)
			if x == nil || y == nil || x.Type != y.Type {
				break
			}
			e := &Expr{Kind: v.Op.String(), X: x, Y: y}
			switch v.Op {
			case token.ADD:
				if x.Type != "int" {
					return nil, l.fail(v, "expected index addition")
				}
				e.Type = "int"
				pending = append(pending, e)
			case token.EQL, token.NEQ, token.LSS, token.GTR, token.LEQ, token.GEQ:
				e.Type = "bool"
				if v.Op == token.EQL && x.Kind == "read" && y.Kind == "key" {
					e.X, e.Y = y, x
				}
			default:
				return nil, l.fail(v, "unsupported operation")
			}
			l.values[v] = e
			continue
		case *ssa.If:
			cond := l.value(v.Cond)
			if cond == nil || !ordered(pending, cond) {
				break
			}
			yes, err := l.edge(b, b.Succs[0])
			if err != nil {
				return nil, err
			}
			no, err := l.edge(b, b.Succs[1])
			if err != nil {
				return nil, err
			}
			return &Node{Kind: "branch", Cond: cond, Yes: yes, No: no}, nil
		case *ssa.Jump:
			n, err := l.edge(b, b.Succs[0])
			if err != nil {
				return nil, err
			}
			if len(pending) != 0 && (b.Succs[0] != l.header || !ordered(pending, n.Acc, n.I)) {
				break
			}
			return n, nil
		case *ssa.Return:
			x := l.value(v.Results[0])
			if x == nil || !ordered(pending, x) {
				break
			}
			return &Node{Kind: "return", Value: x}, nil
		case *ssa.MakeInterface:
			c, ok := v.X.(*ssa.Const)
			panicOp, isPanic := b.Instrs[j+1].(*ssa.Panic)
			if ok && c.Value != nil && c.Value.Kind() == constant.String && isPanic && panicOp.X == v && len(pending) == 0 {
				return &Node{Kind: "panic"}, nil
			}
		}
		return nil, l.fail(inst, "unsupported operation or reordered partial expression")
	}
	return nil, fmt.Errorf("missing terminator in %s", l.f)
}
