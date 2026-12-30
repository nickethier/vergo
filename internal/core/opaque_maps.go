package core

import (
	"fmt"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Some code only asks how many entries a map has, or whether it has a key. The
// model then has the keys, also if the elements are pointers, functions,
// channels, interfaces or structs without a model. Such an element is a struct whose only
// field is skipped, so nothing can refer to it, and Vergo refuses every
// instruction that gets one out of a map or puts one in.

const opaqueRecord = "record:element "

// opaqueElement reports whether a map can have elements of type t although t has
// no model itself.
func opaqueElement(t types.Type) bool {
	switch types.Unalias(t).Underlying().(type) {
	case *types.Pointer, *types.Signature, *types.Chan, *types.Interface, *types.Struct, *types.Slice, *types.Map:
		return true
	}
	return false
}

// opaqueMap returns the element type of a map like that, or nil.
func opaqueMap(t types.Type) types.Type {
	m, ok := types.Unalias(t).Underlying().(*types.Map)
	if !ok || !mapKey(primitive(m.Key())) || !opaqueElement(m.Elem()) {
		return nil
	}
	return m.Elem()
}

// noteMet notes in seen, if there is one, that an attempt met something that another
// attempt treats differently.
func noteMet(seen *bool) {
	if seen != nil {
		*seen = true
	}
}

// opaque returns the model of an element of type t.
func (l *lowering) opaque(t types.Type) string {
	name := types.TypeString(t, (*types.Package).Path)
	if l.graph == nil || !opaqueElement(t) || strings.ContainsAny(name, "[]") {
		return ""
	}
	if !l.opaqueMaps {
		noteMet(l.meetsOpaque)
		return ""
	}
	key := opaqueRecord + name
	if l.p.Records == nil {
		l.p.Records = map[string]Record{}
	}
	l.p.Records[key] = Record{Name: "Element", Fields: []Field{}, Skipped: []SkippedField{{0, "element", name}}}
	return key
}

func opaqueAssumption(id string) string {
	return fmt.Sprintf("Elements of type %s in a map are not modeled. The code asks only for the number of entries and for their keys. The proof says nothing about the elements.", strings.TrimPrefix(id, opaqueRecord))
}

// withOpaqueMaps lowers f again with a model for the keys of such maps. err says
// why the other attempts failed, and stays the answer.
func (g *graph) withOpaqueMaps(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if g.opaqueMaps || g.heldMaps || g.triedOpaque || !strings.Contains(err.Error(), "map[") && !strings.Contains(err.Error(), "is not modeled") && !strings.Contains(err.Error(), "unsupported argument") {
		return nil, err
	}
	if g.fieldMaps && g.meetsOpaque != nil && !*g.meetsOpaque {
		return nil, err // It would fail in the same way.
	}
	g.triedOpaque = true
	other := g.withFields()
	other.opaqueMaps = true
	if p, second := other.checked(f, args...); second == nil {
		return p, nil
	}
	return nil, err
}

// checkOpaque refuses code that uses an element without a model. It also refuses
// elements that could have one, because a struct that leads back to itself has
// none for its own maps.
func (l *lowering) checkOpaque() error {
	if l.opaqueMaps {
		return l.findOpaque()
	}
	if l.meetsOpaque != nil && !*l.meetsOpaque && l.findOpaque() != nil {
		noteMet(l.meetsOpaque)
	}
	return nil
}

func (l *lowering) findOpaque() error {
	hidden := func(m ssa.Value) bool {
		return opaqueMap(l.resolve(m.Type())) != nil
	}
	for v := range l.f.Signature.Results().Variables() {
		if opaqueMap(l.resolve(v.Type())) != nil {
			return fmt.Errorf("%s: unsupported result %s", l.f, v.Type())
		}
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.MapUpdate:
				if hidden(v.Map) {
					return l.fail(v, "element without a model in a map")
				}
			case *ssa.Lookup:
				if isGoMap(l.resolve(v.X.Type())) && hidden(v.X) && !v.CommaOk {
					return l.fail(v, "element without a model in a map")
				}
			case *ssa.Extract:
				var m ssa.Value
				at := 0
				switch from := v.Tuple.(type) {
				case *ssa.Lookup:
					m = from.X
				case *ssa.Next:
					if r, ok := from.Iter.(*ssa.Range); ok {
						m, at = r.X, 2
					}
				}
				if m != nil && v.Index == at && len(*v.Referrers()) != 0 && isGoMap(l.resolve(m.Type())) && hidden(m) {
					return l.fail(v, "element without a model in a map")
				}
			}
		}
	}
	return nil
}
