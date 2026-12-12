package loop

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

// Load extracts a natural loop from a package function in the current build context.
// Its preheader initializes two int phis with zero and the input length.
func Load(dir, pattern, name string) (*Program, error) {
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pattern)
	if err != nil {
		return nil, err
	}
	if len(pkgs) != 1 {
		return nil, fmt.Errorf("%q: expected exactly one package, got %d", pattern, len(pkgs))
	}
	p := pkgs[0]
	if len(p.Errors) > 0 {
		return nil, p.Errors[0]
	}
	if p.IllTyped || p.Types == nil || p.TypesSizes == nil {
		return nil, fmt.Errorf("%s: missing type information", pattern)
	}
	if _, ok := p.Types.Scope().Lookup(name).(*types.Func); !ok {
		return nil, fmt.Errorf("%s: no package-level function %q", p.PkgPath, name)
	}
	_, src := ssautil.Packages(pkgs, 0)
	src[0].Build()
	fn := src[0].Func(name)
	if fn == nil || len(fn.Blocks) == 0 {
		return nil, fmt.Errorf("%s.%s: missing Go body", p.PkgPath, name)
	}
	l := &loader{fn: fn, values: make(map[ssa.Value]*Expr), visited: make(map[*ssa.BasicBlock]bool)}
	out := &Program{Version: 1, Package: p.PkgPath, Function: name, Bits: int(p.TypesSizes.Sizeof(types.Typ[types.Int]) * 8)}
	sig := fn.Signature
	if sig.TypeParams().Len() != 0 || sig.Variadic() || len(fn.Params) != 2 || sig.Results().Len() != 1 ||
		!types.Identical(fn.Params[0].Type(), types.NewSlice(types.Typ[types.Uint64])) ||
		!types.Identical(fn.Params[1].Type(), types.Typ[types.Uint64]) ||
		!types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]) {
		return nil, fmt.Errorf("%s: expected func([]uint64, uint64) int", l.pos(fn.Pos()))
	}
	l.values[fn.Params[1]] = &Expr{Kind: "key", Type: "uint64", Pos: l.pos(fn.Params[1].Pos())}
	if err := l.init(out); err != nil {
		return nil, err
	}
	out.Step, err = l.block(l.header)
	if err != nil {
		return nil, err
	}
	out.Helper = l.helper
	if len(l.visited) != len(fn.Blocks) {
		return nil, fmt.Errorf("%s: unsupported disconnected blocks", l.pos(fn.Pos()))
	}
	if err := Validate(out); err != nil {
		return nil, fmt.Errorf("%s: %w", l.pos(fn.Pos()), err)
	}
	return out, nil
}

type loader struct {
	fn      *ssa.Function
	header  *ssa.BasicBlock
	slots   [2]*ssa.Phi
	helper  *Helper
	values  map[ssa.Value]*Expr
	visited map[*ssa.BasicBlock]bool
}

func (l *loader) pos(at token.Pos) string {
	if !at.IsValid() {
		at = l.fn.Pos()
	}
	p := l.fn.Prog.Fset.PositionFor(at, false)
	return fmt.Sprintf("%s:%d:%d", filepath.Base(p.Filename), p.Line, p.Column)
}

func (l *loader) value(v ssa.Value) *Expr {
	if e := l.values[v]; e != nil {
		return e
	}
	if c, ok := v.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Int && constant.Sign(c.Value) >= 0 {
		t := types.Unalias(c.Type())
		if t == types.Typ[types.Int] || t == types.Typ[types.Uint64] {
			return &Expr{Kind: "const", Type: t.String(), Value: c.Value.ExactString(), Pos: l.pos(c.Pos())}
		}
	}
	return nil
}

func (l *loader) isLen(c *ssa.Call) bool {
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && b.Name() == "len" && len(c.Call.Args) == 1 && c.Call.Args[0] == l.fn.Params[0]
}

func (l *loader) init(out *Program) error {
	entry := l.fn.Blocks[0]
	l.visited[entry] = true
	if len(entry.Succs) != 1 {
		return fmt.Errorf("%s: expected loop preheader", l.pos(l.fn.Pos()))
	}
	for _, i := range entry.Instrs[:len(entry.Instrs)-1] {
		c, ok := i.(*ssa.Call)
		if !ok || !l.isLen(c) {
			return fmt.Errorf("%s: unsupported preheader operation %s", l.pos(i.Pos()), i)
		}
		l.values[c] = &Expr{Kind: "len", Type: "int", Pos: l.pos(c.Pos())}
	}
	l.header = entry.Succs[0]
	pred := slices.Index(l.header.Preds, entry)
	if len(l.header.Preds) < 2 {
		return fmt.Errorf("%s: missing loop back edge", l.pos(l.fn.Pos()))
	}
	// Assign slots by initial value, independent of declaration or phi order.
	for _, i := range l.header.Instrs {
		phi, ok := i.(*ssa.Phi)
		if !ok {
			break
		}
		init := l.value(phi.Edges[pred])
		if init == nil || init.Type != "int" || !(init.Kind == "len" || init.Kind == "const" && init.Value == "0") {
			return fmt.Errorf("%s: expected initial index zero or input length", l.pos(phi.Pos()))
		}
		slot, kind := 0, "lo"
		if init.Kind == "len" {
			slot, kind = 1, "hi"
		}
		if l.slots[slot] != nil {
			return fmt.Errorf("%s: duplicate index initializer", l.pos(phi.Pos()))
		}
		l.slots[slot], out.Init[slot] = phi, init
		l.values[phi] = &Expr{Kind: kind, Type: "int", Pos: l.pos(phi.Pos())}
	}
	if l.slots[0] == nil || l.slots[1] == nil {
		return fmt.Errorf("%s: expected two loop index phis", l.pos(l.fn.Pos()))
	}
	return nil
}

func (l *loader) edge(from, to *ssa.BasicBlock) (*Node, error) {
	if to != l.header {
		return l.block(to)
	}
	i := slices.Index(to.Preds, from)
	a, b := l.value(l.slots[0].Edges[i]), l.value(l.slots[1].Edges[i])
	if a == nil || b == nil {
		return nil, fmt.Errorf("%s: unsupported loop edge arguments", l.pos(l.fn.Pos()))
	}
	return &Node{Kind: "next", A: a, B: b}, nil
}

// Check that expanding expressions evaluates every partial operation before
// leaving this block, in its original order. Later uses may recompute a
// successful expression because no mutations or external effects are allowed.
func checkOrder(pending []*Expr, roots ...*Expr) error {
	if len(pending) == 0 {
		return nil
	}
	seen := map[*Expr]bool{}
	var walk func(*Expr)
	walk = func(e *Expr) {
		if e == nil || seen[e] {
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
	if len(pending) > 0 {
		return fmt.Errorf("%s: dead, hoisted or reordered operation %s", pending[0].Pos, pending[0].Kind)
	}
	return nil
}

func (l *loader) block(b *ssa.BasicBlock) (*Node, error) {
	if l.visited[b] {
		return nil, fmt.Errorf("%s: extra cycle or internal join at block %d", l.pos(l.fn.Pos()), b.Index)
	}
	l.visited[b] = true
	var pending []*Expr
	for j := 0; j < len(b.Instrs); j++ {
		i := b.Instrs[j]
		at := l.pos(i.Pos())
		switch x := i.(type) {
		case *ssa.Phi:
			if b == l.header && l.values[x] != nil {
				continue
			}
		case *ssa.Call:
			if l.isLen(x) {
				l.values[x] = &Expr{Kind: "len", Type: "int", Pos: at}
				continue
			}
			h, err := l.extractHelper(b, x)
			if err != nil {
				return nil, err
			}
			l.helper = h
			e := &Expr{Kind: "midpoint", Type: "int", X: l.values[l.slots[0]], Y: l.values[l.slots[1]], Pos: at}
			pending = append(pending, e)
			l.values[x] = e
			continue
		case *ssa.IndexAddr:
			load, ok := b.Instrs[j+1].(*ssa.UnOp)
			idx := l.value(x.Index)
			if ok && load.Op == token.MUL && load.X == x && x.X == l.fn.Params[0] && idx != nil && idx.Type == "int" {
				e := &Expr{Kind: "read", Type: "uint64", X: idx, Pos: at}
				pending = append(pending, e)
				l.values[load] = e
				j++
				continue
			}
		case *ssa.BinOp:
			a, c := l.value(x.X), l.value(x.Y)
			if a == nil || c == nil || a.Type != c.Type {
				break
			}
			e := &Expr{Kind: x.Op.String(), X: a, Y: c, Pos: at}
			switch x.Op {
			case token.ADD, token.SUB, token.QUO:
				if a.Type != "int" || x.Op == token.QUO && (c.Kind != "const" || c.Value == "0") {
					return nil, fmt.Errorf("%s: unsupported index arithmetic %s", at, x)
				}
				e.Type = "int"
				pending = append(pending, e)
			case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
				e.Type = "bool"
			default:
				return nil, fmt.Errorf("%s: unsupported operator %s", at, x.Op)
			}
			l.values[x] = e
			continue
		case *ssa.If:
			cond := l.value(x.Cond)
			if cond == nil {
				break
			}
			if err := checkOrder(pending, cond); err != nil {
				return nil, err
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
			if b.Succs[0] != l.header {
				return nil, fmt.Errorf("%s: expected jump to loop header", at)
			}
			n, err := l.edge(b, l.header)
			if err != nil {
				return nil, err
			}
			if err := checkOrder(pending, n.A, n.B); err != nil {
				return nil, err
			}
			return n, nil
		case *ssa.Return:
			a := l.value(x.Results[0])
			if a == nil {
				break
			}
			if err := checkOrder(pending, a); err != nil {
				return nil, err
			}
			return &Node{Kind: "return", A: a}, nil
		}
		return nil, fmt.Errorf("%s: unsupported loop operation %T (%s)", at, i, i)
	}
	return nil, fmt.Errorf("%s: missing terminator", l.pos(l.fn.Pos()))
}
