// Package word models pure uint64 expression DAGs with two uint64 results.
// IDs 0, 1, 2 are the arguments. Each instruction adds one numbered word.
package word

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type Program struct {
	Package, Function string
	Bits              int
	Code              []Instruction
	Return            [2]int
}

type Instruction struct {
	Op      string
	X, Y    int
	Literal string // decimal constant or shift distance
}

func Load(dir, pkg, fn string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pkg)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 || ps[0].IllTyped || len(ps[0].Errors) != 0 || ps[0].TypesSizes == nil {
		return nil, fmt.Errorf("expected one well-typed package")
	}
	_, sp := ssautil.Packages(ps, 0)
	sp[0].Build()
	f := sp[0].Func(fn)
	if f == nil || len(f.Blocks) != 1 || f.Signature.TypeParams().Len() != 0 || f.Signature.Variadic() || len(f.Params) != 3 || f.Signature.Results().Len() != 2 {
		return nil, fmt.Errorf("expected one straight-line function with three uint64 inputs and two uint64 results")
	}
	p := &Program{Package: ps[0].PkgPath, Function: fn, Bits: int(ps[0].TypesSizes.Sizeof(types.Typ[types.Int]) * 8)}
	ids := map[ssa.Value]int{}
	word := types.Typ[types.Uint64]
	for i, v := range f.Params {
		if !types.Identical(v.Type(), word) {
			return nil, fmt.Errorf("parameter %d must be uint64", i)
		}
		ids[v] = i
	}
	for i := range p.Return {
		if !types.Identical(f.Signature.Results().At(i).Type(), word) {
			return nil, fmt.Errorf("result %d must be uint64", i)
		}
	}
	put := func(v ssa.Value, inst Instruction) int {
		id := 3 + len(p.Code)
		ids[v] = id
		p.Code = append(p.Code, inst)
		return id
	}
	lookup := func(v ssa.Value) (int, error) {
		if id, ok := ids[v]; ok {
			return id, nil
		}
		if c, ok := v.(*ssa.Const); ok && types.Identical(c.Type(), word) && c.Value != nil && c.Value.Kind() == constant.Int {
			return put(c, Instruction{Op: "const", Literal: c.Value.ExactString()}), nil
		}
		return 0, fmt.Errorf("unresolved uint64 value %s", v)
	}
	for _, raw := range f.Blocks[0].Instrs {
		switch inst := raw.(type) {
		case *ssa.BinOp:
			if !types.Identical(inst.Type(), word) {
				return nil, fmt.Errorf("non-word operation %s", inst)
			}
			x, err := lookup(inst.X)
			if err != nil {
				return nil, err
			}
			op := Instruction{Op: inst.Op.String(), X: x}
			if inst.Op == token.SHR || inst.Op == token.SHL {
				c, ok := inst.Y.(*ssa.Const)
				if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
					return nil, fmt.Errorf("expected a constant shift distance")
				}
				op.Literal = c.Value.ExactString()
			} else {
				op.Y, err = lookup(inst.Y)
				if err != nil {
					return nil, err
				}
			}
			put(inst, op)
		case *ssa.Return:
			for i, v := range inst.Results {
				p.Return[i], err = lookup(v)
				if err != nil {
					return nil, err
				}
			}
			if err := Validate(p); err != nil {
				return nil, err
			}
			return p, nil
		default:
			return nil, fmt.Errorf("unsupported word instruction %s", raw)
		}
	}
	return nil, fmt.Errorf("missing return")
}
