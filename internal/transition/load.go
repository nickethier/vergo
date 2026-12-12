package transition

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Load extracts a single natural loop with byte parameters, state and result.
// The entry must jump to its header. Non-header joins are specialized to
// each incoming path. No instruction outside the pure, total subset is erased.
func Load(dir, pattern, name string) (*Program, error) {
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pattern)
	if err != nil {
		return nil, err
	}
	if len(pkgs) != 1 {
		return nil, fmt.Errorf("%q: expected one package, got %d", pattern, len(pkgs))
	}
	pkg := pkgs[0]
	if len(pkg.Errors) > 0 {
		return nil, pkg.Errors[0]
	}
	if pkg.IllTyped || pkg.Types == nil || pkg.TypesSizes == nil {
		return nil, fmt.Errorf("%s: missing or invalid types", pattern)
	}
	if _, ok := pkg.Types.Scope().Lookup(name).(*types.Func); !ok {
		return nil, fmt.Errorf("%s: missing package-level function %q", pkg.PkgPath, name)
	}
	_, src := ssautil.Packages(pkgs, 0)
	src[0].Build()
	fn := src[0].Func(name)
	if fn == nil || len(fn.Blocks) == 0 {
		return nil, fmt.Errorf("%s.%s: missing Go body", pkg.PkgPath, name)
	}
	l := byteLoader{fn: fn, active: make(map[*ssa.BasicBlock]bool)}
	out := &Program{Version: 1, Package: pkg.PkgPath, Function: name, Bits: int(pkg.TypesSizes.Sizeof(types.Typ[types.Int]) * 8), Result: "uint8"}
	if err := l.lower(out); err != nil {
		return nil, fmt.Errorf("%s: %w", l.pos(fn.Pos()), err)
	}
	if err := Validate(out); err != nil {
		return nil, fmt.Errorf("%s: %w", l.pos(fn.Pos()), err)
	}
	return out, nil
}

type byteLoader struct {
	fn     *ssa.Function
	header *ssa.BasicBlock
	phis   []*ssa.Phi
	active map[*ssa.BasicBlock]bool
	visits int
}

func (l *byteLoader) pos(at token.Pos) string {
	if !at.IsValid() {
		at = l.fn.Pos()
	}
	p := l.fn.Prog.Fset.PositionFor(at, false)
	return fmt.Sprintf("%s:%d:%d", filepath.Base(p.Filename), p.Line, p.Column)
}

func isByte(t types.Type) bool { return types.Identical(t, types.Typ[types.Uint8]) }

type bindings map[ssa.Value]*Expr

func (l *byteLoader) value(env bindings, v ssa.Value) (*Expr, error) {
	if e := env[v]; e != nil {
		return e, nil
	}
	if c, ok := v.(*ssa.Const); ok && isByte(c.Type()) && c.Value != nil && c.Value.Kind() == constant.Int {
		return &Expr{Kind: "const", Type: "uint8", Value: c.Value.ExactString(), Pos: l.pos(c.Pos())}, nil
	}
	return nil, fmt.Errorf("%s: unsupported value %s", l.pos(v.Pos()), v)
}

func (l *byteLoader) lower(p *Program) error {
	sig := l.fn.Signature
	if sig.TypeParams().Len() != 0 || sig.Recv() != nil || sig.Variadic() || sig.Results().Len() != 1 || !isByte(sig.Results().At(0).Type()) {
		return fmt.Errorf("unsupported byte loop signature %s", sig)
	}
	env := bindings{}
	for i, arg := range l.fn.Params {
		if !isByte(arg.Type()) {
			return fmt.Errorf("unsupported input %s", arg.Type())
		}
		p.Inputs = append(p.Inputs, "uint8")
		env[arg] = &Expr{Kind: "arg", Type: "uint8", Index: i, Pos: l.pos(arg.Pos())}
	}
	entry := l.fn.Blocks[0]
	if len(entry.Succs) != 1 {
		return fmt.Errorf("expected a single jump to loop header")
	}
	if err := l.operations(entry, 0, env); err != nil {
		return err
	}
	l.header = entry.Succs[0]
	if len(l.header.Preds) < 2 {
		return fmt.Errorf("missing loop back edge")
	}
	for _, inst := range l.header.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		if !isByte(phi.Type()) {
			return fmt.Errorf("%s: unsupported loop state %s", l.pos(phi.Pos()), phi.Type())
		}
		l.phis = append(l.phis, phi)
	}
	if len(l.phis) == 0 {
		return fmt.Errorf("missing byte loop state")
	}
	init, err := l.arguments(entry, env)
	if err != nil {
		return err
	}
	for i, phi := range l.phis {
		p.Slots = append(p.Slots, Slot{Type: "uint8", Init: init[i]})
		env[phi] = &Expr{Kind: "slot", Type: "uint8", Index: i, Pos: l.pos(phi.Pos())}
	}
	p.Step, err = l.walk(entry, l.header, env)
	if err != nil {
		return err
	}
	if len(l.active)+1 != len(l.fn.Blocks) {
		return fmt.Errorf("disconnected blocks")
	}
	return nil
}

// All back-edge arguments read the same environment, including when a
// permutation or swap references two previous header slots.
func (l *byteLoader) arguments(pred *ssa.BasicBlock, env bindings) ([]*Expr, error) {
	edge := slices.Index(l.header.Preds, pred)
	if edge < 0 {
		return nil, fmt.Errorf("missing loop predecessor")
	}
	values := make([]*Expr, len(l.phis))
	for i, phi := range l.phis {
		v, err := l.value(env, phi.Edges[edge])
		if err != nil {
			return nil, err
		}
		values[i] = v
	}
	return values, nil
}

func (l *byteLoader) operations(b *ssa.BasicBlock, start int, env bindings) error {
	for _, inst := range b.Instrs[start : len(b.Instrs)-1] {
		op, ok := inst.(*ssa.BinOp)
		if !ok || !isByte(op.X.Type()) || !isByte(op.Y.Type()) {
			return fmt.Errorf("%s: unsupported instruction %s", l.pos(inst.Pos()), inst)
		}
		var typ string
		switch op.Op {
		case token.ADD, token.SUB:
			typ = "uint8"
		case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
			typ = "bool"
		default:
			return fmt.Errorf("%s: unsupported byte operator %s", l.pos(op.Pos()), op.Op)
		}
		x, err := l.value(env, op.X)
		if err != nil {
			return err
		}
		y, err := l.value(env, op.Y)
		if err != nil {
			return err
		}
		env[op] = &Expr{Kind: op.Op.String(), Type: typ, X: x, Y: y, Pos: l.pos(op.Pos())}
	}
	return nil
}

func (l *byteLoader) walk(from, b *ssa.BasicBlock, env bindings) (*Node, error) {
	if b == l.header && from != l.fn.Blocks[0] {
		values, err := l.arguments(from, env)
		if err != nil {
			return nil, err
		}
		return &Node{Kind: "next", Values: values}, nil
	}
	if l.active[b] {
		return nil, fmt.Errorf("additional cycle at block %d", b.Index)
	}
	// Bound expansion before Validate sees the complete tree.
	l.visits++
	if l.visits > maxNodes {
		return nil, fmt.Errorf("too many loop paths")
	}
	l.active[b] = true
	defer func() { l.active[b] = false }()
	start := 0
	if b == l.header {
		start = len(l.phis)
	} else {
		edge := slices.Index(b.Preds, from)
		for _, inst := range b.Instrs {
			phi, ok := inst.(*ssa.Phi)
			if !ok {
				break
			}
			v, err := l.value(env, phi.Edges[edge])
			if err != nil {
				return nil, err
			}
			env[phi] = v
			start++
		}
	}
	if err := l.operations(b, start, env); err != nil {
		return nil, err
	}
	term := b.Instrs[len(b.Instrs)-1]
	switch t := term.(type) {
	case *ssa.Return:
		v, err := l.value(env, t.Results[0])
		if err != nil {
			return nil, err
		}
		return &Node{Kind: "return", Values: []*Expr{v}}, nil
	case *ssa.Jump:
		return l.walk(b, b.Succs[0], env)
	case *ssa.If:
		cond, err := l.value(env, t.Cond)
		if err != nil {
			return nil, err
		}
		yes, err := l.walk(b, b.Succs[0], maps.Clone(env))
		if err != nil {
			return nil, err
		}
		no, err := l.walk(b, b.Succs[1], env)
		if err != nil {
			return nil, err
		}
		return &Node{Kind: "branch", Cond: cond, Yes: yes, No: no}, nil
	}
	return nil, fmt.Errorf("%s: unsupported terminator %s", l.pos(term.Pos()), term)
}
