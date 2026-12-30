package core

import (
	"errors"
	"go/types"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A struct can hold a map that nothing in the call graph writes to. The field is
// then a list of entries, like a map argument. Most functions with such a struct
// never read the map, and a constructor can fill it in ways that have no model.
// So the field is skipped at first, and gets a model only if that fails.

const changesHeldMap = "map that changes after something else can hold it"

// mapField reports whether a struct field of type t can have the model of a map.
// covers says which interfaces have a model, and leads whether a struct leads
// back to the one with the field.
func mapField(t types.Type, covers, leads func(types.Type) bool) bool {
	return mapOf(t, covers, leads, nil)
}

func mapOf(t types.Type, covers, leads func(types.Type) bool, outer []types.Type) bool {
	m, ok := types.Unalias(t).Underlying().(*types.Map)
	return ok && mapKey(primitive(m.Key())) && fieldElement(m.Elem(), covers, leads, outer)
}

// fieldElement reports whether a map in a struct can have elements of type t. A
// struct needs a model for each of its fields.
func fieldElement(t types.Type, covers, leads func(types.Type) bool, outer []types.Type) bool {
	t = types.Unalias(t)
	if len(outer) == maxIRDepth || slices.Contains(outer, t) {
		return false
	}
	if p := primitive(t); p != "" {
		return mapAtom(p) || isSlice(p) || isArray(p) && len(outer) != 0
	}
	if covers != nil && covers(t) {
		return leads == nil || !leads(t)
	}
	outer = append(slices.Clip(outer), t)
	switch u := t.Underlying().(type) {
	case *types.Map:
		return mapOf(t, covers, leads, outer)
	case *types.Slice:
		return listLeaf(u.Elem()) || isStruct(u.Elem()) && fieldElement(u.Elem(), covers, leads, outer)
	case *types.Struct:
		named, ok := t.(*types.Named)
		if !ok {
			return u.NumFields() == 0 // a set
		}
		if !declaredType(named) || leads != nil && leads(t) {
			return false
		}
		if isTime(named) {
			return true
		}
		for f := range u.Fields() {
			if !fieldElement(f.Type(), covers, leads, outer) {
				return false
			}
		}
		return true
	}
	return false
}

func isStruct(t types.Type) bool {
	_, ok := types.Unalias(t).Underlying().(*types.Struct)
	return ok
}

// mapField is mapField for a field of the struct holder.
func (s *skipSet) mapField(holder, t types.Type) bool {
	if !isGoMap(t) {
		return false
	}
	covers := func(t types.Type) bool { return s.variants.covers(t) || s.values && valuePointer(t) != nil }
	return mapField(t, covers, func(t types.Type) bool {
		return s.reachesStruct(t, types.Unalias(holder))
	})
}

// unmodeledMap matches a refusal of a map field, also in a called function.
var unmodeledMap = regexp.MustCompile(`field \S+ of type map\[.* is not modeled`)

// withMapFields lowers f again with a model for maps in struct fields. err says
// why it failed without one, and stays the answer if the maps were not the reason.
func (g *graph) withMapFields(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if g.fieldMaps || !g.missedMap && (g.skips == nil || !g.skips.missed) {
		return nil, err
	}
	other := g.withFields()
	p, second := other.checked(f, args...)
	g.refused, g.missedPart = g.refused || other.refused, g.missedPart || other.missedPart
	g.triedOpaque = other.triedOpaque // It differs from g only in the maps that both would add.
	if second == nil {
		return p, nil
	}
	p, third := g.withHeldMaps(f, nil, args...)
	if third == nil && p != nil {
		return p, nil
	}
	var op *instructionError
	if errors.As(err, &op) && op.feature == FeatureMap || unmodeledMap.MatchString(err.Error()) || strings.Contains(second.Error(), changesHeldMap) || strings.Contains(err.Error(), writesOtherMap) {
		if third != nil {
			return nil, third
		}
		return nil, second
	}
	return nil, err
}

// withFields starts another attempt in which structs can hold maps.
func (g *graph) withFields() *graph {
	other := g.fresh()
	other.fieldMaps, other.pointers, other.values, other.rule = true, g.pointers, g.values, g.rule
	other.variants, other.errors, other.fieldParts = g.variants, g.errors, g.fieldParts
	other.lends, other.readOnly.concrete = g.lends, g.readOnly.concrete
	return other
}

// withPartFields lowers f again with a model for lists and maps of structs that
// have skipped fields. Only code that uses such a list or map needs it. err says
// why the other attempts failed.
func (g *graph) withPartFields(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if g.fieldParts || g.fieldMaps || !g.missedPart || !g.fieldRules().any() {
		return nil, err
	}
	other := g.withFields()
	other.fieldMaps, other.fieldParts = false, true
	p, second := other.checked(f, args...)
	g.refused = g.refused || other.refused
	return p, second
}

// holdsMap reports whether a value of type t is a struct with a map, or has one.
func (p *Program) holdsMap(t string) bool {
	if elem, ok := listElem(t); ok {
		t = elem
	}
	return !isMap(t) && p.holds(t, isMap)
}

// settled reports whether no write to the local map m can come after at. Until
// then a struct that holds m would see the write, and its model would not.
// A loop that comes back to the instruction that made m gets another map.
func settled(m *ssa.MakeMap, at ssa.Instruction) bool {
	for _, ref := range *m.Referrers() {
		switch w := ref.(type) {
		case *ssa.MapUpdate:
		case *ssa.Call:
			if b, builtin := w.Call.Value.(*ssa.Builtin); (!builtin || b.Name() == "len") && (writesMap(w) == "" || w.Call.Args[0] != m) {
				continue
			}
		default:
			continue
		}
		if follows(ref, at, m.Block()) {
			return false
		}
	}
	return true
}
