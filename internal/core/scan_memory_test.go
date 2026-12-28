package core

import (
	"go/types"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// A scan makes copies of code for single roots. What it keeps for the other
// roots must not lead to them, or its memory grows with each root.
func TestScanDropsCopies(t *testing.T) {
	cfg := packageConfig("../../testdata/conformance/m119_readers")
	cfg.Mode = packages.LoadAllSyntax
	ps, err := loadPackages(&cfg, ".")
	if err != nil {
		t.Fatal(err)
	}
	prog, src := allPackages(ps)
	known := sourcesOf(ps, cfg)
	src[0].Build()
	loaded := map[*types.Package]bool{}
	for _, p := range prog.AllPackages() {
		loaded[p.Pkg] = true
	}
	for _, m := range src[0].Members {
		if f, ok := m.(*ssa.Function); ok {
			_, _ = lowerNext(known, f, ps[0].TypesSizes)
		}
	}
	whole := 0
	for _, p := range prog.AllPackages() {
		if loaded[p.Pkg] {
			continue
		}
		if p.Var("init$guard") != nil && p.Func("init").Blocks == nil {
			whole++
		}
		for _, m := range p.Members {
			if f, ok := m.(*ssa.Function); ok && f.Blocks != nil && f.Object() != nil {
				t.Errorf("%s keeps the body of a copy", f)
			}
		}
	}
	if whole == 0 {
		t.Error("no root needed a copy of its package")
	}
	check := func(what string, p *types.Package) {
		t.Helper()
		if p != nil && !loaded[p] {
			t.Errorf("%s leads to a copy of %s", what, p.Path())
		}
	}
	for p, src := range known.sources.packages {
		if src.temporary {
			t.Errorf("a source leads to a copy of %s", p.Path())
		}
		loaded[p] = true // Every root shares the package of readFunction.
	}
	for f := range known.sources.mentions {
		check("a call", f.Pkg())
	}
	for f := range known.sources.uses {
		check("a use", f.Pkg())
	}
	for p := range known.variables {
		check("a variable", p.Pkg)
	}
	for f := range known.sources.steps {
		check("an interface step", f.Pkg.Pkg)
	}
	shared := known.code.shared
	for f := range shared.notes {
		check("a note", f.Pkg.Pkg)
	}
	for f := range shared.elements {
		check("an element note", f.Pkg.Pkg)
	}
	for n := range shared.keys {
		check("a key", n.Obj().Pkg())
	}
	for x := range shared.fields {
		if n, ok := x.(*types.Named); ok {
			check("a field", n.Obj().Pkg())
		}
	}
	for v := range shared.variants {
		if n, ok := types.Unalias(derefType(v.held)).(*types.Named); ok {
			check("a method", n.Obj().Pkg())
		}
	}
}
