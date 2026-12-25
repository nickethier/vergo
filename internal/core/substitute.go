package core

import (
	"go/token"
	"go/types"
	"slices"
)

// substitute replaces type parameters in t. It returns nil for a type that it
// does not support.
func substitute(t types.Type, by map[*types.TypeParam]types.Type) types.Type {
	list := func(from *types.Tuple) (*types.Tuple, bool) {
		var out []*types.Var
		changed := false
		for v := range from.Variables() {
			n := substitute(v.Type(), by)
			if n == nil {
				return nil, false
			}
			changed = changed || n != v.Type()
			out = append(out, types.NewVar(v.Pos(), v.Pkg(), v.Name(), n))
		}
		if !changed {
			return from, true
		}
		return types.NewTuple(out...), true
	}
	elem := func(from types.Type, rebuild func(types.Type) types.Type) types.Type {
		n := substitute(from, by)
		if n == nil {
			return nil
		}
		if n == from {
			return t
		}
		return rebuild(n)
	}
	switch x := t.(type) {
	case *types.Basic:
		return t
	case *types.Alias:
		if n := substitute(types.Unalias(x), by); n != types.Unalias(x) {
			return n
		}
		return t
	case *types.TypeParam:
		return by[x]
	case *types.Pointer:
		return elem(x.Elem(), func(e types.Type) types.Type { return types.NewPointer(e) })
	case *types.Slice:
		return elem(x.Elem(), func(e types.Type) types.Type { return types.NewSlice(e) })
	case *types.Array:
		return elem(x.Elem(), func(e types.Type) types.Type { return types.NewArray(e, x.Len()) })
	case *types.Chan:
		return elem(x.Elem(), func(e types.Type) types.Type { return types.NewChan(x.Dir(), e) })
	case *types.Map:
		key, value := substitute(x.Key(), by), substitute(x.Elem(), by)
		if key == nil || value == nil {
			return nil
		}
		if key == x.Key() && value == x.Elem() {
			return t
		}
		return types.NewMap(key, value)
	case *types.Tuple:
		if out, ok := list(x); ok {
			return out
		}
		return nil
	case *types.Signature:
		params, ok := list(x.Params())
		results, other := list(x.Results())
		if !ok || !other {
			return nil
		}
		if params == x.Params() && results == x.Results() && x.TypeParams().Len() == 0 {
			return t
		}
		return types.NewSignatureType(nil, nil, nil, params, results, x.Variadic())
	case *types.Named:
		if x.TypeArgs().Len() == 0 {
			return t
		}
		args := slices.Collect(x.TypeArgs().Types())
		changed := false
		for i, a := range args {
			n := substitute(a, by)
			if n == nil {
				return nil
			}
			changed = changed || n != a
			args[i] = n
		}
		if !changed {
			return t
		}
		out, err := types.Instantiate(nil, x.Origin(), args, false)
		if err != nil {
			return nil
		}
		return out
	case *types.Struct:
		for f := range x.Fields() {
			if substitute(f.Type(), by) != f.Type() {
				return nil
			}
		}
		return t
	case *types.Interface:
		// A constraint is not the type of a value. Other interfaces stay outside
		// if a method uses a type parameter.
		for m := range x.Methods() {
			if substitute(m.Type(), by) != m.Type() {
				return nil
			}
		}
		return t
	}
	return nil
}

// typeList makes the list of type arguments that go/types has no function for.
func typeList(args []types.Type) *types.TypeList {
	if len(args) == 0 {
		return nil
	}
	name := types.NewTypeName(token.NoPos, nil, "list", nil)
	named := types.NewNamed(name, types.NewStruct(nil, nil), nil)
	params := make([]*types.TypeParam, len(args))
	for i := range params {
		params[i] = types.NewTypeParam(types.NewTypeName(token.NoPos, nil, "T", nil), types.Universe.Lookup("any").Type())
	}
	named.SetTypeParams(params)
	t, err := types.Instantiate(nil, named, args, false)
	if err != nil {
		return nil
	}
	return t.(*types.Named).TypeArgs()
}
