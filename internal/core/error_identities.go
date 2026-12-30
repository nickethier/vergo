package core

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const (
	ComparableErrorsKey        = "comparable_errors"
	ComparableErrorsAssumption = "An error that comes from outside the checked code holds a value that == can compare and that is equal to itself. It holds no slice, map, function or NaN."
)

func (p *Program) comparesErrors() bool {
	return p.Records[errorRecord].Identity != 0 || slices.ContainsFunc(p.Callees, (*Program).comparesErrors)
}

// safeErrors checks the module as well as the packages loaded for the rule.
// The latter include test declarations. An outside assumption must never
// exclude a counterexample that uses a non-comparable error declared here.
func (s *sourceTable) safeErrors() bool {
	if s == nil {
		return false
	}
	if s.comparableErrors != nil {
		return *s.comparableErrors
	}
	ok := false
	s.comparableErrors = &ok
	s.loadModule()
	if s.moduleErr != nil || len(s.module) == 0 {
		return false
	}
	for _, p := range s.module {
		if p.TypesInfo == nil || len(p.Errors) != 0 || !safeErrorTypes(p.TypesInfo) {
			return false
		}
	}
	for pkg, src := range s.packages {
		if src.temporary {
			continue
		}
		for _, p := range s.module {
			if sameModule(p.Types, pkg) && !safeErrorTypes(src.info) {
				return false
			}
		}
	}
	ok = true
	return true
}

func safeErrorTypes(info *types.Info) bool {
	for _, obj := range info.Defs {
		n, ok := obj.(*types.TypeName)
		if !ok || n.IsAlias() || types.IsInterface(n.Type()) {
			continue
		}
		if types.Implements(n.Type(), errorType.Underlying().(*types.Interface)) && !reflexiveType(n.Type()) {
			return false
		}
	}
	return true
}

// Pointers compare by address. An interface field, even in a comparable
// struct, can still hold a value whose comparison panics.
func reflexiveType(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		return x.Info()&(types.IsFloat|types.IsComplex) == 0
	case *types.Pointer, *types.Chan:
		return true
	case *types.Array:
		return reflexiveType(x.Elem())
	case *types.Struct:
		for i := range x.NumFields() {
			if !reflexiveType(x.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// Only outside errors have arbitrary identities. A local constructor must
// not supply the same default identity for two distinct errors.
func (s *variantSet) canTrackErrors(seen map[*ssa.Function]bool) bool {
	if len(s.types[errorRecord]) != 0 || len(s.errors.made) != 0 {
		return false
	}
	for f := range seen {
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				switch v := inst.(type) {
				case *ssa.MakeInterface:
					if isError(v.Type()) {
						return false
					}
				case *ssa.Call:
					if makesNew(v) {
						return false
					}
				case *ssa.TypeAssert:
					if isError(v.AssertedType) {
						return false
					}
				case *ssa.ChangeInterface:
					if isError(v.Type()) {
						return false
					}
				}
			}
		}
	}
	return true
}

// Some built-in models construct errors without a conversion in the SSA.
// Only nil and package variables have a known identity in such a record.
func (p *Program) untrackedErrors() bool {
	return visitExpressions(p, func(e *Expr) bool {
		if e.Op != "struct" || e.Type != errorRecord {
			return false
		}
		kind := e.Args[variantKind]
		return kind.Op != "const" || constantKind(kind) > p.Records[errorRecord].Leaves
	}) || slices.ContainsFunc(p.Callees, (*Program).untrackedErrors)
}
