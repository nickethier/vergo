package modcontract

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"golang.org/x/tools/go/packages"
)

func typedPredicate(t *testing.T, args, expr string) (*packages.Package, ast.Expr, Parameters) {
	t.Helper()
	source := `package quota
type Byte uint8
const one = 1
var global uint64
func helper() bool
func contract(` + args + `) bool {
	return ` + expr + `
}`
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, "quota_test.go", source, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}}
	pkg, err := new(types.Config).Check("quota", fs, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	params := pkg.Scope().Lookup("contract").(*types.Func).Signature().Params()
	var vars Parameters
	for i := 0; i < params.Len(); i++ {
		if v := params.At(i); v.Name() == "result" {
			vars.Results = append(vars.Results, v)
		} else {
			vars.Inputs = append(vars.Inputs, v)
		}
	}
	body := f.Decls[len(f.Decls)-1].(*ast.FuncDecl).Body
	return &packages.Package{Fset: fs, TypesInfo: info}, body.List[0].(*ast.ReturnStmt).Results[0], vars
}

func TestLowerPredicate(t *testing.T) {
	for _, tc := range []struct {
		args, expr string
		kind       ClauseKind
		yes, no    []uint64
	}{
		{"limit, used, result uint64", "used <= limit", Requires, []uint64{2, 2}, []uint64{2, 3}},
		{"limit, used, result uint64", "result == limit - used", Ensures, []uint64{0, 1, ^uint64(0)}, []uint64{0, 1, 0}},
		{"n Byte, flag bool", "(n + one == 0 || n < 2) && !flag", Requires, []uint64{255, 0}, []uint64{1, 1}},
		{"n uint64, enabled bool", "enabled != false && n >= 1 && n > 0", Requires, []uint64{1, 1}, []uint64{0, 1}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			p, e, v := typedPredicate(t, tc.args, tc.expr)
			c, err := LowerPredicate(p, e, v, tc.kind, 32)
			if err != nil {
				t.Fatal(err)
			}
			s := c.Predicate.Spec()
			if c.Kind != tc.kind || c.At.Filename != "quota_test.go" || c.At.Line != 7 || s.Width != 32 || len(s.Assumptions)+len(s.Dependencies) != 0 {
				t.Fatalf("%+v %+v", c, s)
			}
			for want, args := range map[bool][]uint64{true: tc.yes, false: tc.no} {
				if got, err := c.Predicate.Eval(args); err != nil || got != want {
					t.Errorf("Eval(%v) = %v, %v, want %v", args, got, err, want)
				}
			}
		})
	}
}

func TestRejectPredicate(t *testing.T) {
	for _, expr := range []string{"result == x", "global == x", "x * x == x", "x/x == 1", "true || helper()", "func() bool { global++; return true }()", "x == uint64(1)", "len([1]uint64{result}) == 1"} {
		t.Run(expr, func(t *testing.T) {
			p, e, v := typedPredicate(t, "x, result uint64", expr)
			if _, err := LowerPredicate(p, e, v, Requires, 64); err == nil {
				t.Fatal("accepted unsupported predicate")
			}
		})
	}
	p, e, v := typedPredicate(t, "x uint64", "x == 1")
	_, _, other := typedPredicate(t, "x uint64", "x == 1")
	if _, err := LowerPredicate(p, e, other, Requires, 64); err == nil {
		t.Fatal("accepted unrelated same-name parameter")
	}
	if _, err := LowerPredicate(p, e.(*ast.BinaryExpr).X, v, Requires, 64); err == nil {
		t.Fatal("accepted non-boolean predicate")
	}
	p, e, v = typedPredicate(t, "x int", "true")
	if _, err := LowerPredicate(p, e, v, Requires, 64); err == nil {
		t.Fatal("accepted signed input")
	}
}
