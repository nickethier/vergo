package modcontract

import (
	"fmt"
	"go/types"
	"strings"
)

// Resolve checks an external declaration against a statically resolved Go
// function. The caller supplies the marker type and functions from the same
// type-checking universe. Successful binding implies no verification support.
func Resolve(b Binding) (*types.Func, error) {
	d := b.Declaration
	if d == nil || d.Pkg() == nil || b.Context == nil {
		return nil, fmt.Errorf("missing contract declaration, package or context type")
	}
	suffix, ok := strings.CutPrefix(d.Name(), "Contract")
	if !ok || strings.HasPrefix(suffix, "_") {
		return nil, fmt.Errorf("invalid contract declaration name %q", d.Name())
	}
	sig := d.Signature()
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() != 0 {
		return nil, fmt.Errorf("%s must be a non-generic, non-variadic package function with no results", d.Name())
	}
	params := sig.Params()
	if params.Len() == 0 || !types.Identical(params.At(0).Type(), b.Context) {
		return nil, fmt.Errorf("%s requires %s as its first parameter", d.Name(), b.Context)
	}

	target := b.Explicit
	if target == nil {
		target, _ = d.Pkg().Scope().Lookup(suffix).(*types.Func)
		if target == nil {
			return nil, fmt.Errorf("%s has no matching package function, specify c.For(target)", d.Name())
		}
	}
	if target == d {
		return nil, fmt.Errorf("%s cannot target itself", d.Name())
	}

	// For a method expression the receiver is the first input. A variadic
	// input is represented by its slice type inside the target function.
	fn := target.Signature()
	var want []*types.Var
	if fn.Recv() != nil {
		want = append(want, fn.Recv())
	}
	for _, tuple := range []*types.Tuple{fn.Params(), fn.Results()} {
		for i := 0; i < tuple.Len(); i++ {
			want = append(want, tuple.At(i))
		}
	}
	if params.Len() != 1+len(want) {
		return nil, fmt.Errorf("%s has %d parameters, want %d for %s including context", d.Name(), params.Len(), 1+len(want), target.FullName())
	}
	for i, v := range want {
		if got := params.At(i + 1).Type(); !types.Identical(got, v.Type()) {
			return nil, fmt.Errorf("%s parameter %d has type %s, want %s for %s", d.Name(), i+2, got, v.Type(), target.FullName())
		}
	}
	return target, nil
}
