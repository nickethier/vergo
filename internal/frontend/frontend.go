// Package frontend extracts one Go function into Vergo's acyclic scalar IR.
package frontend

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"

	"github.com/nickethier/vergo/internal/ir"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ErrUnsupported identifies functions outside the phase 1 scalar subset.
var ErrUnsupported = errors.New("unsupported Go function")

// Load selects a single package in the current build context and a package-level
// function. It returns no program if even an unused SSA instruction is unsupported.
func Load(dir, pattern, name string) (*ir.Program, error) {
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pattern)
	if err != nil {
		return nil, fmt.Errorf("loading %q: %w", pattern, err)
	}
	if len(pkgs) != 1 {
		return nil, fmt.Errorf("%q: expected exactly one package, got %d", pattern, len(pkgs))
	}
	p := pkgs[0]
	if len(p.Errors) != 0 {
		return nil, fmt.Errorf("loading %q: %s", pattern, p.Errors[0])
	}
	if p.IllTyped || p.Types == nil {
		return nil, fmt.Errorf("%q: package or dependency is ill-typed", pattern)
	}
	obj, ok := p.Types.Scope().Lookup(name).(*types.Func)
	if !ok {
		return nil, fmt.Errorf("%s: no package-level function %q", p.PkgPath, name)
	}
	_, src := ssautil.Packages(pkgs, 0)
	src[0].Build()
	fn := src[0].Func(name)
	if fn == nil || len(fn.Blocks) == 0 {
		return nil, fmt.Errorf("%s: function %q has no Go body", p.Fset.PositionFor(obj.Pos(), false), name)
	}
	prog, err := extract(fn)
	if err != nil {
		return nil, fmt.Errorf("%w: %w", ErrUnsupported, err)
	}
	return prog, nil
}

func scalar(t types.Type) string {
	switch types.Unalias(t) {
	case types.Typ[types.Uint64]:
		return "uint64"
	case types.Typ[types.Bool]:
		return "bool"
	}
	return ""
}

type lowering struct {
	fn  *ssa.Function
	out *ir.Program
	ids map[ssa.Value]int
}

func (l *lowering) pos(at token.Pos) string {
	if !at.IsValid() {
		at = l.fn.Pos()
	}
	p := l.fn.Prog.Fset.PositionFor(at, false)
	return fmt.Sprintf("%s:%d:%d", filepath.Base(p.Filename), p.Line, p.Column)
}

func extract(fn *ssa.Function) (*ir.Program, error) {
	l := &lowering{fn: fn, ids: make(map[ssa.Value]int)}
	sig := fn.Signature
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() != 1 {
		return nil, fmt.Errorf("%s: unsupported signature %s", l.pos(fn.Pos()), sig)
	}
	result := sig.Results().At(0)
	out := &ir.Program{Version: ir.Version, Package: fn.Pkg.Pkg.Path(), Function: fn.Name(),
		Result: scalar(result.Type()), Blocks: make([]ir.Block, len(fn.Blocks))}
	if out.Result == "" {
		return nil, fmt.Errorf("%s: unsupported result type %s", l.pos(result.Pos()), result.Type())
	}
	l.out = out
	for i, p := range fn.Params {
		typ := scalar(p.Type())
		if typ == "" {
			return nil, fmt.Errorf("%s: unsupported parameter type %s", l.pos(p.Pos()), p.Type())
		}
		out.Inputs = append(out.Inputs, typ)
		l.ids[p] = i
	}

	if err := l.declare(); err != nil {
		return nil, err
	}
	for _, b := range fn.Blocks {
		if err := l.lower(b); err != nil {
			return nil, err
		}
	}
	// Catch cycles, including irreducible goto loops, and validate all edge uses.
	if err := ir.Validate(out); err != nil {
		return nil, fmt.Errorf("%s: %w", l.pos(fn.Pos()), err)
	}
	return out, nil
}

func (l *lowering) declare() error {
	ids := l.ids
	// SSA block order need not be dominance order. First intern constants and
	// collect all definitions so edges can refer to values in later blocks.
	var defs []ssa.Value
	for _, b := range l.fn.Blocks {
		for _, inst := range b.Instrs {
			at := l.pos(inst.Pos())
			if !supported(inst) {
				return fmt.Errorf("%s: unsupported operation %T (%s)", at, inst, inst)
			}
			if v, ok := inst.(ssa.Value); ok {
				if scalar(v.Type()) == "" {
					return fmt.Errorf("%s: unsupported type %s", at, v.Type())
				}
				defs = append(defs, v)
			}
			for _, operand := range inst.Operands(nil) {
				c, ok := (*operand).(*ssa.Const)
				if !ok {
					continue
				}
				if _, exists := ids[c]; exists {
					continue
				}
				typ := scalar(c.Type())
				if typ == "" || c.Value == nil {
					return fmt.Errorf("%s: unsupported constant %s", at, c)
				}
				ids[c] = len(ids)
				l.out.Blocks[0].Ops = append(l.out.Blocks[0].Ops, ir.Op{
					ID: ids[c], Type: typ, Kind: "const", Value: c.Value.ExactString(), Pos: at,
				})
			}
		}
	}
	for _, v := range defs {
		ids[v] = len(ids)
	}
	return nil
}

func (l *lowering) lower(b *ssa.BasicBlock) error {
	ids := l.ids
	dst := &l.out.Blocks[b.Index]
	for _, inst := range b.Instrs {
		at := l.pos(inst.Pos())
		var args []int
		for _, operand := range inst.Operands(nil) {
			id, ok := ids[*operand]
			if !ok {
				return fmt.Errorf("%s: unsupported operand %T", at, *operand)
			}
			args = append(args, id)
		}
		switch i := inst.(type) {
		case *ssa.Phi:
			dst.Params = append(dst.Params, ir.Param{ID: ids[i], Type: scalar(i.Type())})
		case *ssa.BinOp:
			dst.Ops = append(dst.Ops, ir.Op{ID: ids[i], Type: scalar(i.Type()), Kind: i.Op.String(), Args: args, Pos: at})
		case *ssa.UnOp:
			dst.Ops = append(dst.Ops, ir.Op{ID: ids[i], Type: scalar(i.Type()), Kind: i.Op.String(), Args: args, Pos: at})
		case *ssa.Return:
			dst.Term = ir.Term{Kind: "return", Value: args[0], Pos: at}
		case *ssa.If:
			dst.Term = ir.Term{Kind: "if", Value: args[0], Pos: l.pos(i.Cond.Pos())}
		case *ssa.Jump:
			dst.Term = ir.Term{Kind: "jump", Pos: at}
		}
	}
	for _, succ := range b.Succs {
		pred := slices.Index(succ.Preds, b)
		e := ir.Edge{Target: succ.Index}
		// Each phi indexes its incoming values by predecessor, not successor.
		// The consumer must bind this vector simultaneously.
		for _, i := range succ.Instrs {
			phi, ok := i.(*ssa.Phi)
			if !ok {
				break
			}
			e.Args = append(e.Args, ids[phi.Edges[pred]])
		}
		dst.Term.Edges = append(dst.Term.Edges, e)
	}
	return nil
}

func supported(inst ssa.Instruction) bool {
	switch i := inst.(type) {
	case *ssa.Phi, *ssa.If, *ssa.Jump, *ssa.Return:
		return true
	case *ssa.BinOp:
		switch i.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
			token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return true
		}
	case *ssa.UnOp:
		return i.Op == token.NOT
	}
	return false
}
