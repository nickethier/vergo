package modcontract

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"github.com/nickethier/vergo/internal/logic"
	"golang.org/x/tools/go/packages"
)

// LowerPredicate accepts only total, pure scalar expressions. Both sides
// of a short-circuit operator must be admissible, even if one is dead.
func LowerPredicate(pkg *packages.Package, expr ast.Expr, vars Parameters, kind ClauseKind, width uint8) (Clause, error) {
	if pkg == nil || pkg.Fset == nil || pkg.TypesInfo == nil || expr == nil {
		return Clause{}, fmt.Errorf("missing typed predicate")
	}
	at := pkg.Fset.PositionFor(expr.Pos(), false)
	args := vars.Inputs
	switch kind {
	case Requires:
	case Ensures:
		args = slices.Concat(args, vars.Results)
	default:
		return Clause{}, fmt.Errorf("%s: unknown clause kind %q", at, kind)
	}
	b := predicateBuilder{info: pkg.TypesInfo, args: make(map[*types.Var]uint64), spec: logic.Spec{Width: width}}
	for i, v := range args {
		_, duplicate := b.args[v]
		if v == nil || duplicate || predicateSort(v.Type()) == 0 {
			return Clause{}, fmt.Errorf("%s: invalid or unsupported predicate parameter %d (%v)", at, i+1, v)
		}
		b.spec.Inputs = append(b.spec.Inputs, predicateSort(v.Type()))
		b.args[v] = uint64(i)
	}
	root, err := b.expr(expr)
	if err != nil {
		return Clause{}, fmt.Errorf("%s: %w", at, err)
	}
	b.spec.Conclusion = root
	o, err := logic.New(b.spec)
	if err != nil {
		return Clause{}, fmt.Errorf("%s: %w", at, err)
	}
	return Clause{Kind: kind, At: at, Predicate: o}, nil
}

func predicateSort(t types.Type) logic.Sort {
	if t == nil {
		return 0
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return 0
	}
	switch b.Kind() {
	case types.Bool, types.UntypedBool:
		return logic.Bool
	case types.Uint8:
		return logic.BV8
	case types.Uint64:
		return logic.BV64
	}
	return 0
}

type predicateBuilder struct {
	info    *types.Info
	args    map[*types.Var]uint64
	spec    logic.Spec
	visited int
}

func (b *predicateBuilder) add(n logic.Node) uint32 {
	b.spec.Nodes = append(b.spec.Nodes, n)
	return uint32(len(b.spec.Nodes) - 1)
}

func (b *predicateBuilder) expr(e ast.Expr) (uint32, error) {
	b.visited++
	if b.visited > logic.MaxItems {
		return 0, logic.ErrLimit
	}
	tv := b.info.Types[e]
	sort := predicateSort(tv.Type)
	if sort == 0 {
		return 0, fmt.Errorf("unsupported predicate type %v", tv.Type)
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return b.expr(x.X)
	case *ast.Ident, *ast.BasicLit:
		if tv.Value != nil {
			var value uint64
			if tv.Value.Kind() == constant.Bool {
				if constant.BoolVal(tv.Value) {
					value = 1
				}
			} else {
				var ok bool
				value, ok = constant.Uint64Val(constant.ToInt(tv.Value))
				if !ok {
					return 0, fmt.Errorf("unsupported predicate constant %v", tv.Value)
				}
			}
			return b.add(logic.Node{Op: logic.Const, Sort: sort, Value: value}), nil
		}
		if id, ok := x.(*ast.Ident); ok {
			v, _ := b.info.Uses[id].(*types.Var)
			if idx, ok := b.args[v]; ok {
				return b.add(logic.Node{Op: logic.Arg, Sort: sort, Value: idx}), nil
			}
			return 0, fmt.Errorf("%s is not an available predicate parameter", id.Name)
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			a, err := b.expr(x.X)
			if err != nil {
				return 0, err
			}
			return b.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{a}}), nil
		}
	case *ast.BinaryExpr:
		l, err := b.expr(x.X)
		if err != nil {
			return 0, err
		}
		r, err := b.expr(x.Y)
		if err != nil {
			return 0, err
		}
		return b.binary(x.Op, sort, l, r)
	}
	return 0, fmt.Errorf("unsupported predicate expression %T", e)
}

func (b *predicateBuilder) binary(op token.Token, sort logic.Sort, l, r uint32) (uint32, error) {
	var kind logic.Op
	switch op {
	case token.ADD:
		kind = logic.Add
	case token.SUB:
		kind = logic.Sub
	case token.GTR:
		kind, l, r = logic.Lt, r, l
	case token.GEQ:
		kind, l, r = logic.Le, r, l
	case token.LSS:
		kind = logic.Lt
	case token.LEQ:
		kind = logic.Le
	case token.EQL:
		kind = logic.Eq
	case token.NEQ:
		l = b.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{l, r}})
		return b.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{l}}), nil
	case token.LAND, token.LOR:
		yes, no := r, r
		if op == token.LAND {
			no = b.add(logic.Node{Op: logic.Const, Sort: logic.Bool})
		} else {
			yes = b.add(logic.Node{Op: logic.Const, Sort: logic.Bool, Value: 1})
		}
		return b.add(logic.Node{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{l, yes, no}}), nil
	default:
		return 0, fmt.Errorf("unsupported predicate operator %s", op)
	}
	return b.add(logic.Node{Op: kind, Sort: sort, Args: []uint32{l, r}}), nil
}
