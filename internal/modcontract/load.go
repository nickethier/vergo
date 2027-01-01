package modcontract

import (
	"context"
	"fmt"
	"go/types"
	"runtime"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/gotarget"
	"golang.org/x/tools/go/packages"
)

// Load resolves the caller selection first. Go loads test files only for
// explicit roots, so request module dependencies by import path in the
// second pass, without adding their callers to the selected build.
func Load(ctx context.Context, dir string, sel Selection) (Source, error) {
	if len(sel.Patterns) == 0 {
		return Source{}, fmt.Errorf("empty caller selection")
	}
	sel.Patterns = slices.Clone(sel.Patterns)
	sel.Tags = slices.Clone(sel.Tags)
	if sel.GOOS == "" {
		sel.GOOS = runtime.GOOS
	}
	if sel.GOARCH == "" {
		sel.GOARCH = runtime.GOARCH
	}
	sizes := types.SizesFor("gc", sel.GOARCH)
	if sizes == nil {
		return Source{}, fmt.Errorf("unknown GOARCH %q", sel.GOARCH)
	}
	cfg := &packages.Config{Context: ctx, Dir: dir, Mode: packages.NeedName | packages.NeedImports | packages.NeedDeps | packages.NeedModule | packages.NeedFiles, Env: gotarget.Platform(sel.GOOS + "/" + sel.GOARCH).Environ()}
	if len(sel.Tags) > 0 {
		cfg.BuildFlags = []string{"-tags=" + strings.Join(sel.Tags, ",")}
	}
	roots, err := packages.Load(cfg, sel.Patterns...)
	if err != nil {
		return Source{}, err
	}
	if len(roots) == 0 {
		return Source{}, fmt.Errorf("no packages matched %q", sel.Patterns)
	}
	selected := map[string]bool{}
	for _, p := range roots {
		if len(p.Errors) > 0 {
			return Source{}, p.Errors[0]
		}
		selected[p.PkgPath] = true
	}
	patterns := slices.Clone(sel.Patterns)
	packages.Visit(roots, func(p *packages.Package) bool {
		if p.Module != nil && !selected[p.PkgPath] && p.PkgPath != MarkerPath {
			patterns = append(patterns, p.PkgPath)
		}
		return true
	}, nil)
	cfg.Tests = true
	cfg.Mode = packages.LoadAllSyntax | packages.NeedForTest | packages.NeedModule
	ps, err := packages.Load(cfg, patterns...)
	if err != nil {
		return Source{}, err
	}
	packages.Visit(ps, func(p *packages.Package) bool {
		if err == nil && len(p.Errors) > 0 {
			err = p.Errors[0]
		}
		return err == nil
	}, nil)
	if err != nil {
		return Source{}, err
	}
	src := Source{Scope: sel, Width: uint8(sizes.Sizeof(types.Typ[types.Int]) * 8)}
	seen := map[string]bool{}
	for _, p := range ps {
		path := p.PkgPath
		if p.ForTest != "" {
			path = p.ForTest
		}
		if selected[path] {
			src.Packages = append(src.Packages, p)
			if p.ForTest == "" {
				seen[path] = true
			}
		} else {
			src.Dependencies = append(src.Dependencies, p)
		}
	}
	for path := range selected {
		if !seen[path] {
			return Source{}, fmt.Errorf("lost selected package %s during test loading", path)
		}
	}
	return src, nil
}
