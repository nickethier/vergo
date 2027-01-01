package modcontract

import (
	"go/ast"
	"go/types"
	"golang.org/x/tools/go/packages"
)

const MarkerPath = "github.com/nickethier/vergo/pkg/contract"

// Source is one selected build. Load test variants for specification
// discovery independently of whether test callers are selected.
type Source struct {
	Scope        Selection
	Packages     []*packages.Package
	Dependencies []*packages.Package
	Width        uint8
}

// Parameters names predicate inputs by object identity. Results follow
// inputs for Ensures. Use unnamed variables to preserve every position.
type Parameters struct {
	Inputs, Results []*types.Var
}

// PredicateLowerer translates a validated clause in its original package.
type PredicateLowerer func(pkg *packages.Package, expr ast.Expr, vars Parameters, kind ClauseKind, width uint8) (Clause, error)

// TargetOf identifies the declared function independently of import aliases.
func TargetOf(f *types.Func, args []types.Type) Target {
	q := func(p *types.Package) string { return p.Path() }
	t := Target{Name: f.Name()}
	if f.Pkg() != nil {
		t.Package = f.Pkg().Path()
	}
	if r := f.Signature().Recv(); r != nil {
		t.Receiver = types.TypeString(r.Type(), q)
	}
	for i, a := range args {
		if i > 0 {
			t.Instance += ","
		}
		t.Instance += types.TypeString(a, q)
	}
	return t
}
