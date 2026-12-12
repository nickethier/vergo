package loop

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

// LoadIndex specializes a verified SSA shape to []uint64. The range header
// carries the previous index, so we use its post-increment value as lo.
// The immutable upper bound hi doubles as the internal miss sentinel.
func LoadIndex(dir, pattern, name string) (*Program, error) {
	ps, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax, Env: append(os.Environ(), "GOPACKAGESDRIVER=off")}, pattern)
	if err != nil {
		return nil, err
	}
	if len(ps) != 1 || ps[0].IllTyped || len(ps[0].Errors) != 0 || ps[0].TypesSizes == nil {
		return nil, fmt.Errorf("expected one well-typed package")
	}
	p := ps[0]
	_, src := ssautil.Packages(ps, 0)
	src[0].Build()
	f := src[0].Func(name)
	if f == nil || !indexShape(f) {
		return nil, fmt.Errorf("%s.%s: expected a slices.Index range scan with a -1 miss", p.PkgPath, name)
	}
	lo, hi := &Expr{Kind: "lo", Type: "int"}, &Expr{Kind: "hi", Type: "int"}
	key := &Expr{Kind: "key", Type: "uint64"}
	read := &Expr{Kind: "read", Type: "uint64", X: lo}
	inc := &Expr{Kind: "+", Type: "int", X: lo, Y: &Expr{Kind: "const", Type: "int", Value: "1"}}
	match := &Node{Kind: "branch", Cond: &Expr{Kind: "==", Type: "bool", X: key, Y: read},
		Yes: &Node{Kind: "return", A: lo}, No: &Node{Kind: "next", A: inc, B: hi}}
	out := &Program{Version: 1, MissMinusOne: true, Package: p.PkgPath, Function: name, Bits: int(p.TypesSizes.Sizeof(types.Typ[types.Int]) * 8),
		Init: [2]*Expr{{Kind: "const", Type: "int", Value: "0"}, {Kind: "len", Type: "int"}},
		Step: &Node{Kind: "branch", Cond: &Expr{Kind: "<", Type: "bool", X: lo, Y: hi}, Yes: match, No: &Node{Kind: "return", A: hi}}}
	return out, Validate(out)
}

func indexShape(f *ssa.Function) bool {
	sig := f.Signature
	if sig.Variadic() || len(f.Params) != 2 || sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]) {
		return false
	}
	u := types.Typ[types.Uint64]
	if sig.TypeParams().Len() != 0 {
		if sig.TypeParams().Len() != 2 {
			return false
		}
		inst, err := types.Instantiate(nil, sig, []types.Type{types.NewSlice(u), u}, true)
		if err != nil {
			return false
		}
		sig = inst.(*types.Signature)
	}
	if !types.Identical(sig.Params().At(0).Type(), types.NewSlice(u)) || !types.Identical(sig.Params().At(1).Type(), u) || len(f.Blocks) != 5 {
		return false
	}
	entry := f.Blocks[0]
	if len(entry.Instrs) != 2 || len(entry.Succs) != 1 {
		return false
	}
	length, ok := entry.Instrs[0].(*ssa.Call)
	if !ok {
		return false
	}
	builtin, ok := length.Call.Value.(*ssa.Builtin)
	if !ok || builtin.Name() != "len" || len(length.Call.Args) != 1 || length.Call.Args[0] != f.Params[0] {
		return false
	}
	head := entry.Succs[0]
	if len(head.Instrs) != 4 || len(head.Preds) != 2 || len(head.Succs) != 2 {
		return false
	}
	phi, a := head.Instrs[0].(*ssa.Phi)
	inc, b := head.Instrs[1].(*ssa.BinOp)
	guard, c := head.Instrs[2].(*ssa.BinOp)
	branch, d := head.Instrs[3].(*ssa.If)
	if !a || !b || !c || !d || inc.Op != token.ADD || inc.X != phi || !intLiteral(inc.Y, 1) || guard.Op != token.LSS || guard.X != inc || guard.Y != length || branch.Cond != guard {
		return false
	}
	body, miss := head.Succs[0], head.Succs[1]
	pred := slices.Index(head.Preds, entry)
	if pred < 0 || head.Preds[1-pred] != body || !intLiteral(phi.Edges[pred], -1) || phi.Edges[1-pred] != inc || len(body.Instrs) != 4 || len(body.Succs) != 2 || body.Succs[1] != head {
		return false
	}
	addr, a := body.Instrs[0].(*ssa.IndexAddr)
	load, b := body.Instrs[1].(*ssa.UnOp)
	equal, c := body.Instrs[2].(*ssa.BinOp)
	test, d := body.Instrs[3].(*ssa.If)
	if !a || !b || !c || !d || addr.X != f.Params[0] || addr.Index != inc || load.Op != token.MUL || load.X != addr || equal.Op != token.EQL || equal.X != f.Params[1] || equal.Y != load || test.Cond != equal {
		return false
	}
	hit := body.Succs[0]
	if len(hit.Instrs) != 1 || len(miss.Instrs) != 1 {
		return false
	}
	yes, a := hit.Instrs[0].(*ssa.Return)
	no, b := miss.Instrs[0].(*ssa.Return)
	return a && b && yes.Results[0] == inc && intLiteral(no.Results[0], -1)
}

func intLiteral(v ssa.Value, n int64) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.Int && constant.Compare(c.Value, token.EQL, constant.MakeInt64(n))
}
