// Package ordercmp lowers acyclic comparisons over uint64 inputs. Numeric
// arguments are only compared, so the Lean model can use unrestricted Nat.
package ordercmp

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Program has two uint64 parameters and an optional same-package unary
// predicate. Calls retain both their argument and the extracted helper body.
type Program struct {
	Package, Function string
	Bits              int
	Result            string
	Body              *Expr
	Helper            string `json:",omitempty"`
	Predicate         *Expr  `json:",omitempty"`
}

// Expr is typed by context. An if's two arms have the same type as its result.
// Integer results are signed constants. The numeric operands of a comparison
// are uint64 arguments or constants, possibly passed through a phi.
type Expr struct {
	Op    string
	Value string `json:",omitempty"`
	Cond  *Expr  `json:",omitempty"`
	X     *Expr  `json:",omitempty"`
	Y     *Expr  `json:",omitempty"`
}

func Load(dir, pkg, fn string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pkg)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 {
		return nil, fmt.Errorf("expected one package")
	}
	p := ps[0]
	if len(p.Errors) > 0 {
		return nil, p.Errors[0]
	}
	if p.IllTyped || p.Types == nil || p.TypesSizes == nil {
		return nil, fmt.Errorf("missing type information")
	}
	_, src := ssautil.Packages(ps, 0)
	src[0].Build()
	f := src[0].Func(fn)
	out := &Program{Package: p.PkgPath, Function: fn, Bits: int(p.TypesSizes.Sizeof(types.Typ[types.Int]) * 8)}
	out.Body, out.Result, err = lower(f, out, false)
	if err != nil {
		return nil, err
	}
	if err = Validate(out); err != nil {
		return nil, err
	}
	return out, nil
}

type loader struct {
	f            *ssa.Function
	p            *Program
	helper       bool
	active, seen map[*ssa.BasicBlock]bool
	count        int
}

func lower(f *ssa.Function, p *Program, helper bool) (*Expr, string, error) {
	arity := 2
	if helper {
		arity = 1
	}
	if f == nil || len(f.Blocks) == 0 || f.Parent() != nil || f.Pkg == nil || f.Signature.Recv() != nil ||
		f.Signature.Variadic() || len(f.Params) != arity || f.Signature.Results().Len() != 1 {
		return nil, "", fmt.Errorf("expected a function with %d uint64 arguments and one result", arity)
	}
	sig := f.Signature
	if sig.TypeParams().Len() != 0 {
		if sig.TypeParams().Len() != 1 {
			return nil, "", fmt.Errorf("expected one type parameter")
		}
		t, err := types.Instantiate(nil, sig, []types.Type{types.Typ[types.Uint64]}, true)
		if err != nil {
			return nil, "", err
		}
		sig = t.(*types.Signature)
	}
	values := map[ssa.Value]*Expr{}
	for i, v := range f.Params {
		if !types.Identical(sig.Params().At(i).Type(), types.Typ[types.Uint64]) {
			return nil, "", fmt.Errorf("expected uint64 parameter %d", i)
		}
		values[v] = &Expr{Op: "arg", Value: strconv.Itoa(i)}
	}
	result := types.Unalias(sig.Results().At(0).Type()).String()
	if result != "bool" && (helper || result != "int") {
		return nil, "", fmt.Errorf("unsupported result %s", result)
	}
	l := loader{f: f, p: p, helper: helper, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
	body, err := l.block(nil, f.Blocks[0], values)
	if err == nil && len(l.seen) != len(f.Blocks) {
		return nil, "", fmt.Errorf("disconnected blocks")
	}
	return body, result, err
}

func (l *loader) fail(i ssa.Instruction, msg string) error {
	pos := i.Pos()
	if !pos.IsValid() {
		pos = l.f.Pos()
	}
	at := l.f.Prog.Fset.PositionFor(pos, false)
	return fmt.Errorf("%s:%d:%d: %s: %s", filepath.Base(at.Filename), at.Line, at.Column, msg, i)
}

func (l *loader) bind(c *ssa.Call) error {
	f := c.Call.StaticCallee()
	if l.helper || f == nil || len(c.Call.Args) != 1 {
		return l.fail(c, "expected one direct unary predicate")
	}
	if origin := f.Origin(); origin != nil {
		args := f.TypeArgs()
		params := l.f.Signature.TypeParams()
		if len(args) != 1 || !(types.Identical(args[0], types.Typ[types.Uint64]) ||
			params.Len() == 1 && types.Identical(args[0], params.At(0))) {
			return l.fail(c, "unsupported helper specialization")
		}
		f = origin
	}
	if f.Pkg != l.f.Pkg || f == l.f || f.Parent() != nil || f.Signature.Recv() != nil {
		return l.fail(c, "expected same-package predicate")
	}
	if l.p.Predicate != nil {
		if l.p.Helper != f.Name() {
			return l.fail(c, "multiple helper functions")
		}
		return nil
	}
	predicate, _, err := lower(f, l.p, true)
	if err != nil {
		return err
	}
	l.p.Helper, l.p.Predicate = f.Name(), predicate
	return nil
}

func lookup(m map[ssa.Value]*Expr, v ssa.Value) *Expr {
	if c, ok := v.(*ssa.Const); ok && c.Value != nil {
		t := types.Unalias(v.Type())
		if t == types.Typ[types.Uint64] || t == types.Typ[types.Int] || t == types.Typ[types.Bool] {
			return &Expr{Op: "const", Value: c.Value.ExactString()}
		}
	}
	return m[v]
}

// Expand a join in the environment of each predecessor. All incoming phi
// values are looked up before the new bindings take effect. Only total,
// side-effect-free instructions may be substituted into later expressions.
func (l *loader) block(from, b *ssa.BasicBlock, prior map[ssa.Value]*Expr) (*Expr, error) {
	l.count += len(b.Instrs)
	if l.active[b] || len(l.active) >= 128 || l.count > 4096 {
		return nil, l.fail(b.Instrs[0], "cycle or oversized comparison")
	}
	l.active[b], l.seen[b] = true, true
	defer delete(l.active, b)
	m := maps.Clone(prior)
	for _, i := range b.Instrs {
		switch v := i.(type) {
		case *ssa.Phi:
			pred := slices.Index(b.Preds, from)
			if pred < 0 {
				return nil, l.fail(v, "missing predecessor")
			}
			m[v] = lookup(prior, v.Edges[pred])
		case *ssa.BinOp:
			switch v.Op {
			case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
				m[v] = &Expr{Op: v.Op.String(), X: lookup(m, v.X), Y: lookup(m, v.Y)}
			default:
				return nil, l.fail(v, "unsupported operation")
			}
		case *ssa.Call:
			if err := l.bind(v); err != nil {
				return nil, err
			}
			m[v] = &Expr{Op: "call", X: lookup(m, v.Call.Args[0])}
		case *ssa.If:
			yes, err := l.block(b, b.Succs[0], m)
			if err != nil {
				return nil, err
			}
			no, err := l.block(b, b.Succs[1], m)
			if err != nil {
				return nil, err
			}
			return &Expr{Op: "if", Cond: lookup(m, v.Cond), X: yes, Y: no}, nil
		case *ssa.Jump:
			return l.block(b, b.Succs[0], m)
		case *ssa.Return:
			return lookup(m, v.Results[0]), nil
		default:
			return nil, l.fail(i, "unsupported comparison instruction")
		}
	}
	return nil, fmt.Errorf("missing terminator")
}
