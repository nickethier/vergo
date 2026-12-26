package core

import (
	"errors"
	"slices"
)

// A map can hold slices, as in groups[k] = append(groups[k], x). Every element
// is then a list, and the rules of slice_ownership.go have to hold for each.
// The append is right only if nothing but the map holds the memory behind the
// element, which these rules ensure:
//
//   - The map starts empty, and only two kinds of slices go into it: one without
//     spare capacity, which the next append copies, and one that append made from
//     the element that it replaces.
//   - The program stores the result of such an append in the map before the next
//     one and before the loop goes on. Two keys can be equal, so the keys do not
//     matter here.
//   - Only one map gets the result, also if two maps were the same before.
//
// Slices from elsewhere can go into a map too, but then it is only read.

var (
	errSharedElement = errors.New("append to a slice in a map that something else may reach")
	errUnstored      = errors.New("append to a slice in a map, whose result does not go back into the map")
)

// holdsSlices reports whether t is a map whose elements are slices.
func holdsSlices(t string) bool {
	_, elem, ok := mapType(t)
	return ok && isSequence(elem)
}

// mapSlices reports whether t is a map whose elements are slices or have slices
// in a field.
func (p *Program) mapSlices(t string) bool {
	_, elem, ok := mapType(t)
	return ok && len(p.slicePlaces(elem)) != 0
}

// mapElement reports whether a map can have elements of type t.
func (p *Program) mapElement(t string) bool {
	_, record := p.Records[t]
	elem, list := listElem(t)
	return record || mapAtom(t) || isSlice(t) || p.supportedList(t) || list && float(elem)
}

// growable reports whether an append may extend an element of m in place.
func (o *ownership) growable(m *Expr) bool {
	for {
		switch m.Op {
		case "const":
			return true
		case "slot":
			return o.grows[m.ID]
		case "map-delete":
			m = m.Args[0]
		case "map-entry":
			key, x, rest := m.Args[0], m.Args[1], m.Args[2]
			grown := x.Op == "append" && x.Args[0].Op == "map-get" &&
				checkKey(x.Args[0].Args[0]) == checkKey(rest) && checkKey(x.Args[0].Args[1]) == checkKey(key)
			if !grown && !o.noSpare(x) {
				return false
			}
			m = rest
		default:
			return false
		}
	}
}

// earlier returns the map to which m adds entries and from which it deletes
// some, and the elements that it adds.
func earlier(m *Expr) (*Expr, []*Expr) {
	var added []*Expr
	for {
		switch m.Op {
		case "map-delete":
			m = m.Args[0]
		case "map-entry":
			added = append(added, m.Args[1])
			m = m.Args[2]
		default:
			return m, added
		}
	}
}

func adds(m, x *Expr) bool {
	_, added := earlier(m)
	return slices.ContainsFunc(added, func(y *Expr) bool { return checkKey(x) == checkKey(y) })
}

// grow checks e, an append to an element of a map, and adds it to the path.
func (o *ownership) grow(e *Expr, past *history) error {
	m := e.Args[0].Args[0]
	if !o.growable(m) {
		return errSharedElement
	}
	for _, x := range past.grown {
		if checkKey(x) == checkKey(e) {
			return nil
		}
		// A later append can come first here, because its map contains the earlier one.
		if !adds(m, x) && !adds(x.Args[0].Args[0], e) {
			return errUnstored
		}
	}
	past.grown = append(past.grown, e)
	return nil
}

// storedGrowth checks that the next visit of a loop finds the results of the
// appends on this path in the maps that it gets.
func storedGrowth(values, grown []*Expr) error {
	for _, v := range values {
		if !holdsSlices(v.Type) {
			continue
		}
		from, _ := earlier(v)
		for _, x := range grown {
			if m, _ := earlier(x.Args[0].Args[0]); checkKey(m) == checkKey(from) && !adds(v, x) {
				return errUnstored
			}
		}
	}
	return nil
}

// keepMaps finds what the maps in slots hold on the next visit.
func (o *ownership) keepMaps(values []*Expr) error {
	held := map[string]int{}
	drop := func(i int) { o.grows[i], o.changed = false, true }
	for i, v := range values {
		if !o.p.mapSlices(v.Type) {
			continue
		}
		if err := o.reaches(v, o.reach[place{index: i}]); err != nil {
			return err
		}
		from, added := earlier(v)
		if from.Op == "slot" {
			held[checkKey(from)]++
		}
		if o.grows[i] && !o.growable(v) {
			drop(i)
		}
		if !o.grows[i] {
			continue // It can have an element of another map, because no append extends its own.
		}
		for _, x := range added {
			if !o.noSpare(x) {
				held[checkKey(x)]++
			}
		}
	}
	for i, v := range values {
		if !o.p.mapSlices(v.Type) || !o.grows[i] {
			continue
		}
		from, added := earlier(v)
		if slices.ContainsFunc(append(added, from), func(x *Expr) bool { return held[checkKey(x)] > 1 }) {
			drop(i)
		}
	}
	return nil
}

// holdMap is hold for a map whose elements have slices.
func (o *ownership) holdMap(m *Expr, now bool, add func(e, root *Expr, inside bool)) error {
	for {
		if err := o.charge(); err != nil {
			return err
		}
		switch m.Op {
		case "map-delete":
			m = m.Args[0]
		case "map-entry":
			if err := o.hold(m.Args[1], now, add); err != nil {
				return err
			}
			m = m.Args[2]
		case "arg", "slot":
			add(m, m, true)
			return nil
		default:
			return o.holdAll(m.Args, now, add)
		}
	}
}
