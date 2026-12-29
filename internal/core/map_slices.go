package core

import (
	"errors"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// A map can hold slices, as in groups[k] = append(groups[k], x). Every element
// is then a list, and the rules of slice_ownership.go have to hold for each.
// The append is right only if nothing but the map holds the memory behind the
// element, which these rules ensure:
//
//   - The map starts empty, or comes from the caller. Only two kinds of slices go
//     into it: one without spare capacity, which the next append copies, and one
//     that append made from the element that it replaces.
//   - The program stores the result of such an append in the map before the next
//     one, before the loop goes on and before it returns. Two keys can be equal, so
//     the keys do not matter here.
//   - Only one map gets the result, also if two maps were the same before.
//
// Slices from elsewhere can go into a map too, but then it is only read. The same
// holds for a slice in a field of an element, as in
//
//	x := groups[k]
//	x.Names = append(x.Names, name)
//	groups[k] = x
//
// A function that appends to an element of a caller's map says so in its summary,
// and the caller checks its own map. An assumption says what the root needs.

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
	return ok && p.elementSlices(elem)
}

// elementSlices reports whether a value of type t is a slice, or has one in a
// field or in an element of a map.
func (p *Program) elementSlices(t string) bool {
	return len(p.slicePlaces(t)) != 0 || p.mapSlices(t) || len(p.mapPlaces(t)) != 0
}

// mapPlaces lists the paths of the maps in a struct of type t for which
// mapSlices is true.
func (p *Program) mapPlaces(t string) []string {
	var out []string
	for i, f := range p.Records[t].Fields {
		at := "." + strconv.Itoa(i)
		if p.mapSlices(f.Type) {
			out = append(out, at)
		}
		for _, path := range p.mapPlaces(f.Type) {
			out = append(out, at+path)
		}
	}
	return out
}

// mapElement reports whether a map can have elements of type t.
func (p *Program) mapElement(t string) bool {
	_, record := p.Records[t]
	elem, list := listElem(t)
	if key, inner, ok := mapType(t); ok {
		return mapKey(key) && p.mapElement(inner)
	}
	return record || mapAtom(t) || isSlice(t) || p.supportedList(t) || list && float(elem)
}

// mapOrigin says what p knows about the map in a place. An append may extend its
// elements in place if owned is set and the inputs in from can be extended too.
type mapOrigin struct {
	owned bool
	from  map[place]bool
}

// growth is an append to an element of a map, or a call that makes some.
type growth struct{ m, by *Expr }

// mapState returns the origin of m, and the keys of the maps that it starts from.
func (o *ownership) mapState(m *Expr) (mapOrigin, []string) {
	none := mapOrigin{}
	for {
		if o.charge() != nil {
			return none, nil
		}
		switch m.Op {
		case "const":
			return mapOrigin{owned: true}, []string{"const"}
		case "map-delete":
			m = m.Args[0]
			continue
		case "map-entry":
			if !o.fits(m.Args[1], m.Args[0], m.Args[2]) || repeats(o.added(m)) {
				return none, nil
			}
			m = m.Args[2]
			continue
		}
		base, at := source(m)
		switch base.Op {
		case "arg":
			if at.path == "" {
				return none, nil // Go code cannot change a map that is itself an argument.
			}
			return mapOrigin{true, map[place]bool{at: false}}, []string{checkKey(m)}
		case "slot":
			if s := o.maps[at]; s != nil && s.owned {
				return *s, []string{checkKey(m)}
			}
		case "call":
			s := o.known[o.p.callee(base.ID)]
			if s == nil || s.keeps[at] == nil || !s.keeps[at].owned {
				return none, nil
			}
			if len(s.keeps[at].from) == 0 {
				return mapOrigin{owned: true}, []string{checkKey(m)}
			}
			out, roots := mapOrigin{true, map[place]bool{}}, []string(nil)
			for in := range s.keeps[at].from {
				arg, keys := o.mapState(o.p.part(base.Args[in.index], in.path))
				if !arg.owned {
					return none, nil
				}
				maps.Copy(out.from, arg.from)
				roots = append(roots, keys...)
			}
			return out, roots
		}
		return none, nil
	}
}

// fits reports whether a map can have x at key in place of what rest has there,
// and an append may still extend each slice in it.
func (o *ownership) fits(x, key, rest *Expr) bool {
	old := &Expr{Op: "map-get", Type: x.Type, Args: []*Expr{rest, key}}
	kept := func(e *Expr, path string) bool {
		return checkKey(e) == checkKey(o.p.part(old, path)) || checkKey(e) == checkKey(o.p.part(latest(old), path))
	}
	for _, path := range o.p.slicePlaces(x.Type) {
		e := o.p.part(x, path)
		if o.noSpare(e) || o.fresh(e) {
			continue
		}
		for !kept(e, path) {
			if e.Op != "append" {
				return false
			}
			e = e.Args[0]
		}
	}
	for _, path := range o.p.mapPlaces(x.Type) {
		if e := o.p.part(x, path); e.Op != "const" && !kept(e, path) {
			return false
		}
	}
	return !o.p.mapSlices(x.Type) || x.Op == "const"
}

// latest returns the element that the path has just stored, if get reads one.
func latest(get *Expr) *Expr {
	if m := get.Args[0]; m.Op == "map-entry" && checkKey(m.Args[0]) == checkKey(get.Args[1]) {
		return m.Args[1]
	}
	return get
}

// fresh reports whether e is a slice that p made, with nothing after its end.
// Other slices can still have its memory, see added.
func (o *ownership) fresh(e *Expr) bool {
	for e.Op == "append" && e.Args[0].Op != "const" {
		e = e.Args[0]
	}
	switch base, _ := source(e); base.Op {
	case "append", "list", "make", "byte-copy", "slot", "call":
		from := o.origin(e)
		return from.owned && len(from.from) == 0
	}
	return false
}

// elementGrowth returns the map whose element e appends to, or nil.
func elementGrowth(e *Expr) *Expr {
	if e.Op != "append" {
		return nil
	}
	x := e.Args[0]
	for x.Op == "append" {
		x = x.Args[0]
	}
	if base, _ := source(x); base.Op == "map-get" {
		return base.Args[0]
	}
	return nil
}

// includes reports whether the map m has the result of y.
func (o *ownership) includes(m *Expr, y growth) bool {
	for {
		if o.charge() != nil {
			return false
		}
		switch m.Op {
		case "map-delete":
			m = m.Args[0]
			continue
		case "map-entry":
			for _, path := range o.p.slicePlaces(m.Args[1].Type) {
				for e := o.p.part(m.Args[1], path); e.Op == "append"; e = e.Args[0] {
					if checkKey(e) == checkKey(y.by) {
						return true
					}
				}
			}
			m = m.Args[2]
			continue
		}
		base, at := source(m)
		if base.Op != "call" {
			return false
		}
		s := o.known[o.p.callee(base.ID)]
		if s == nil || s.keeps[at] == nil {
			return false
		}
		if checkKey(base) == checkKey(y.by) {
			return true // storedGrowth checked this for the results of the callee.
		}
		for in := range s.keeps[at].from {
			if o.includes(o.p.part(base.Args[in.index], in.path), y) {
				return true
			}
		}
		return false
	}
}

// grow checks a growth of the elements of a map, and adds it to the path.
func (o *ownership) grow(y growth, past *history) error {
	state, roots := o.mapState(y.m)
	if !state.owned {
		return errSharedElement
	}
	for in := range state.from {
		o.grown[in] = true
	}
	for _, x := range past.grown {
		if checkKey(x.by) == checkKey(y.by) && checkKey(x.m) == checkKey(y.m) {
			return nil
		}
		// A later append can come first here, because its map contains the earlier one.
		if o.includes(y.m, x) || o.includes(x.m, y) {
			continue
		}
		// Two owned maps share nothing, but not every new map has a key of its own.
		_, others := o.mapState(x.m)
		if common(roots, others) || common(o.added(y.m), o.added(x.m)) {
			return errUnstored
		}
	}
	if err := o.claim(y.m, past); err != nil {
		return err
	}
	if y.by.Op == "append" && y.by.Args[0].Op == "append" {
		if err := o.add(y.by.Args[0], checkKey(y.by), past); err != nil {
			return err
		}
	}
	past.grown = append(past.grown, y)
	return nil
}

func common(a, b []string) bool {
	return slices.ContainsFunc(a, func(x string) bool { return slices.Contains(b, x) })
}

func repeats(keys []string) bool {
	slices.Sort(keys)
	return len(slices.Compact(slices.Clone(keys))) != len(keys)
}

// claim records that appends to the elements of m may extend the slices that the
// path stored in it, so that nothing else does.
func (o *ownership) claim(m *Expr, past *history) error {
	for _, e := range o.addedSlices(m) {
		if err := o.add(e, "map", past); err != nil {
			return err
		}
	}
	return nil
}

// eachMap calls f for each map whose elements have slices in values.
func (p *Program) eachMap(values []*Expr, f func(at place, m *Expr)) {
	for i, v := range values {
		if p.mapSlices(v.Type) {
			f(place{index: i}, v)
		}
		for _, path := range p.mapPlaces(v.Type) {
			f(place{i, path}, p.part(v, path))
		}
	}
}

// storedGrowth checks that the results of the appends on this path are in the
// maps that the next visit of a loop or the caller gets. Otherwise a later append
// to the same element could overwrite one of them.
func (o *ownership) storedGrowth(n *Node, step bool, past history) error {
	state := o.maps
	if n.Kind == "return" {
		state = o.keeps
	} else if n.Kind != "next" {
		return nil
	}
	if n.Kind == "return" && !slices.ContainsFunc(o.p.Results, o.p.elementSlices) {
		return nil // Nothing that the caller gets can show a later append.
	}
	var err error
	o.p.eachMap(n.Values, func(at place, m *Expr) {
		if s := state[at]; s != nil && s.owned && err == nil {
			err = o.claim(m, &past)
		}
	})
	if err != nil {
		return err
	}
	for _, y := range past.grown {
		from, roots := o.mapState(y.m)
		stored, lost := false, false
		o.p.eachMap(n.Values, func(at place, m *Expr) {
			if o.includes(m, y) {
				stored = true
				return
			}
			if _, others := o.mapState(m); !common(roots, others) && !common(o.added(y.m), o.added(m)) {
				return
			}
			if s := state[at]; n.Kind == "return" && s != nil {
				s.owned = false
			} else {
				lost = true
			}
		})
		if lost || !stored && len(from.from) != 0 {
			return errUnstored
		}
		if step && fromInput(roots) {
			return errUnstored // The next visit would append to the same element again.
		}
	}
	return nil
}

// fromInput reports whether one of the maps that mapState names is an input.
func fromInput(roots []string) bool {
	return slices.ContainsFunc(roots, func(r string) bool { return strings.Contains(r, `"arg"`) })
}

// taken reports whether a slot may have extended elements of one of the inputs.
func (o *ownership) taken(from map[place]bool) bool {
	for _, s := range o.maps {
		for in := range from {
			if _, ok := s.from[in]; ok {
				return true
			}
		}
	}
	return false
}

// keepMaps finds what the maps in slots or results hold at an exit.
func (o *ownership) keepMaps(n *Node, state map[place]*mapOrigin, step bool) error {
	held := map[string]int{}
	from := map[place]int{}
	var err error
	o.p.eachMap(n.Values, func(at place, m *Expr) {
		if n.Kind == "next" && err == nil {
			err = o.reaches(m, o.reach[at])
		}
		s := state[at]
		if s == nil || !s.owned {
			return // It can have an element of another map, because no append extends its own.
		}
		now, roots := o.mapState(m)
		if !now.owned || step && fromInput(roots) && o.taken(now.from) {
			s.owned, o.changed = false, true
			return
		}
		for in := range now.from {
			from[in]++
			if merge(s.from, in, false) {
				o.changed = true
			}
		}
		for _, r := range roots {
			if r != "const" && len(now.from) == 0 {
				held[r]++
			}
		}
		for _, x := range o.added(m) {
			held[x]++
		}
	})
	if err != nil {
		return err
	}
	o.p.eachMap(n.Values, func(at place, m *Expr) {
		s := state[at]
		if s == nil || !s.owned {
			return
		}
		now, roots := o.mapState(m)
		shared := slices.ContainsFunc(slices.Concat(roots, o.added(m)), func(r string) bool { return held[r] > 1 })
		for in := range now.from {
			shared = shared || from[in] > 1
		}
		if shared {
			s.owned, o.changed = false, true
		}
	})
	return nil
}

// added lists the slices with spare capacity that m adds to the map it comes from.
func (o *ownership) added(m *Expr) []string {
	var keys []string
	for _, e := range o.addedSlices(m) {
		keys = append(keys, checkKey(e))
	}
	return keys
}

func (o *ownership) addedSlices(m *Expr) (out []*Expr) {
	replaced := map[string]bool{}
	for {
		switch m.Op {
		case "map-delete":
			m = m.Args[0]
		case "map-entry":
			if key := checkKey(m.Args[0]); !replaced[key] {
				replaced[key] = true
				for _, path := range o.p.slicePlaces(m.Args[1].Type) {
					if e := o.p.part(m.Args[1], path); !o.noSpare(e) {
						out = append(out, e)
					}
				}
			}
			m = m.Args[2]
		default:
			return out
		}
	}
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
		case "field":
			// The map of a struct. The struct itself would lead back here.
			add(m, m, true)
			base, _ := source(m)
			if base.Op == "arg" || base.Op == "slot" {
				return nil
			}
			return o.holdAll(base.Args, now, add)
		default:
			return o.holdAll(m.Args, now, add)
		}
	}
}
