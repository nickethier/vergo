package core

import (
	"fmt"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa/ssautil"
)

// LowerTypedScalar uses the caller's already checked syntax, including
// build selection and any erased specification guards. Do not reload
// source for copy-based fallbacks, which would restore the guards.
func LowerTypedScalar(pkg *packages.Package, name string) (*Program, error) {
	if pkg == nil || pkg.IllTyped || pkg.Types == nil || pkg.TypesSizes == nil || len(pkg.Errors) > 0 || len(pkg.Syntax) == 0 {
		return nil, fmt.Errorf("missing typed source for %s", name)
	}
	_, ps := ssautil.AllPackages([]*packages.Package{pkg}, 0)
	ps[0].Build()
	f := ps[0].Func(name)
	if f == nil || f.TypeParams().Len() != 0 {
		return nil, fmt.Errorf("expected a concrete package function %s", name)
	}
	return lowerRoot(f, pkg.TypesSizes)
}
