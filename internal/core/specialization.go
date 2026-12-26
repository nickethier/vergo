package core

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"github.com/nickethier/vergo/internal/selector"
	"golang.org/x/tools/go/ssa"
)

func resolveSelector(pkg *types.Package, s string) (string, []types.Type, error) {
	if !strings.Contains(s, "[") {
		return s, nil, nil
	} // includes methods
	// Set[string].Has is the method Has with these type arguments of Set.
	method := ""
	if i := strings.LastIndex(s, "]."); i >= 0 {
		s, method = s[:i+1], s[i+1:]
		if !token.IsIdentifier(method[1:]) {
			return "", nil, fmt.Errorf("invalid function selector %q", s+method)
		}
	}
	name, names, ok := selector.Parse(s)
	if !ok {
		return "", nil, fmt.Errorf("invalid function selector %q", s)
	}
	args := make([]types.Type, len(names))
	for i, n := range names {
		tv, err := types.Eval(token.NewFileSet(), pkg, token.NoPos, n)
		if err != nil {
			return "", nil, fmt.Errorf("type argument %q: %w", n, err)
		}
		if !tv.IsType() {
			return "", nil, fmt.Errorf("unsupported type argument %q", n)
		}
		args[i] = tv.Type
	}
	return name + method, args, nil
}

// Check the full identity tree before lowering to a representation. A
// parameter can be absent from the underlying type, as in Tagged[*T]
// with underlying [2]uint16. Its occurrence must still be resolved.
func resolvedArgument(t types.Type) bool {
	switch x := types.Unalias(t).(type) {
	case *types.Named:
		if x.TypeArgs().Len() != x.TypeParams().Len() {
			return false
		}
		for i := 0; i < x.TypeArgs().Len(); i++ {
			if !resolvedArgument(x.TypeArgs().At(i)) {
				return false
			}
		}
		return true
	case *types.Basic:
		return true
	case *types.Slice:
		return resolvedArgument(x.Elem())
	case *types.Array:
		return resolvedArgument(x.Elem())
	case *types.Map:
		return resolvedArgument(x.Key()) && resolvedArgument(x.Elem())
	}
	return false
}

func concreteArgument(t types.Type) bool {
	if !resolvedArgument(t) {
		return false
	}
	switch x := types.Unalias(t).Underlying().(type) {
	case *types.Basic, *types.Slice, *types.Array:
		return primitive(t) != ""
	case *types.Map:
		return primitive(x.Key()) != "" && primitive(x.Elem()) != ""
	}
	return false
}

// The SSA instance is the cache key within its caller. Lower the shared
// origin body under the caller's substitution, including forwarded arguments.
func (l *lowering) instance(f *ssa.Function) (*ssa.Function, []types.Type) {
	if origin := f.Origin(); origin != nil {
		args := make([]types.Type, len(f.TypeArgs()))
		for i, t := range f.TypeArgs() {
			args[i] = l.resolve(t)
		}
		return origin, args
	}
	return f, nil
}

func (l *lowering) sameInstance(args []types.Type) bool {
	params := l.f.Signature.TypeParams()
	if params.Len() != len(args) {
		return false
	}
	for i, t := range args {
		if !types.Identical(l.resolve(params.At(i)), t) {
			return false
		}
	}
	return true
}

func (l *lowering) typeArguments(sig *types.Signature) []string {
	var args []string
	for i := 0; i < sig.TypeParams().Len(); i++ {
		args = append(args, types.TypeString(l.resolve(sig.TypeParams().At(i)), nil))
	}
	return args
}

// entryBoundary selects a specialized root ABI. Its zero value uses ordinary
// value lowering. Body-dependent checks (including the recovery block) stay
// in the SSA probe, which both discovery and explicit selection run.
type entryBoundary struct {
	storage   bool
	mapElem   string
	mapRoots  int        // source roots, excluding wire padding
	mapResult *types.Var // unsupported result of an otherwise eligible map function
	unwind    bool
	records   recordBoundary
}

// Call after specialize. Only the map frontend currently carries type
// substitutions through its specialized memory representation.
func (l *lowering) entryBoundary(sig *types.Signature) entryBoundary {
	if l.specialized != nil {
		return mapBoundary(l.specialized)
	}
	if storageSignature(sig) {
		return entryBoundary{storage: true}
	}
	if root := mapBoundary(sig); root != (entryBoundary{}) {
		return root
	}
	if unwindSignature(sig) {
		return entryBoundary{unwind: true}
	}
	return entryBoundary{records: recordSignature(sig)}
}
