package core

import (
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// LoadMemory is Load without the model that treats pointers as values. Tests of
// what the other model rejects use it, because Load may still accept the code.
func LoadMemory(dir, pkg, fn string) (*Program, error) {
	roots, _, err := inspectRoots(dir, pkg, []string{fn}, func(_ *errorSources, f *ssa.Function, sizes types.Sizes, args ...types.Type) (*Program, error) {
		return newGraph(f.Prog, sizes).checked(f, args...)
	})
	if err != nil {
		return nil, err
	}
	return roots[0], nil
}
