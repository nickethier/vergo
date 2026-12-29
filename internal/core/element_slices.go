package core

import (
	"errors"
	"maps"
	"slices"
	"strconv"
)

// A list can hold structs with slices, as in
//
//	t.rows[i].vals = append(t.rows[i].vals, v)
//
// The append may write behind the last element of the old slice, where only a
// longer slice sees it. So all other holders of the old slice are safe, and just
// one thing goes wrong: a second append to the same slice, which writes the same
// cell. These rules prevent it:
//
//   - A list is separate if nothing but an append through this list extends a
//     slice in one of its elements. A new list is separate as long as only slices
//     without spare capacity go into it, which the next append copies. The other
//     slice that can go in is one that append made from the slice that it
//     replaces.
//   - Append gets only slices from separate lists, and each append contains the
//     results of all earlier ones: it extends one of them, or its list has them.
//   - A slot, a result or an argument that must be separate shares its slices
//     with no other one.
//
// The code here checks this for a whole program at a time. A caller of a program
// that appends to an element of an argument has to pass a separate list.

var (
	errElementAppend = errors.New("append to a slice that something else may reach")
	errElementLost   = errors.New("append to a slice in an element of a list, whose result does not go back into the list")
)

// elementLists describes the lists in the slots of a program. The place of a
// list stands for the slices in its elements.
type elementLists struct {
	o       *ownership
	slots   map[place]bool           // the lists that are separate
	from    map[place]map[place]bool // the inputs from which a list has elements
	spent   map[place]bool           // inputs that an append before the loop used
	inLoop  bool                     // The expressions are those of a visit.
	changed bool
}

// listGrowth is an append to a slice in an element of a list.
type listGrowth struct {
	key   string
	path  string          // the field with the slice, or anyField
	names map[string]bool // that of the append, and what the slice and its list come from
	in    *listTrace
}

// anyField stands for the slices in all fields. A slice of one field never gets
// into another field of a separate list, so other appends do not meet.
const anyField = "*"

// listTrace describes how the program made a list.
type listTrace struct {
	separate bool
	roots    map[string]bool // the slots, arguments and calls whose elements it may have
	direct   map[place]bool  // the arguments among the roots
	inputs   map[place]bool  // the arguments from which it has elements, also through slots
	contains map[string]bool // the appends whose results it has
}

// names returns the roots of the list and the appends that it contains.
func (t *listTrace) names() map[string]bool {
	out := maps.Clone(t.roots)
	maps.Copy(out, t.contains)
	return out
}

// lost reports whether what has these names comes from the same slices as g, but
// not from the result of g.
func (g listGrowth) lost(names map[string]bool) bool {
	if names[g.key] {
		return false
	}
	for name := range g.names {
		if names[name] {
			return true
		}
	}
	return false
}

func (g listGrowth) meets(path string) bool {
	return g.path == path || g.path == anyField || path == anyField
}

// nestedPlaces lists the paths in a value of type t to lists whose elements hold
// slices.
func (p *Program) nestedPlaces(t string) (out []string) {
	for _, path := range p.slicePlaces(t) {
		if p.nestedList(p.part(&Expr{Op: "arg", Type: t}, path).Type) {
			out = append(out, path)
		}
	}
	return out
}

func (p *Program) nestedList(t string) bool {
	elem, ok := listElem(t)
	return ok && len(p.slicePlaces(elem)) != 0
}

// grownBy returns the argument that e extends, if e is an append or the result
// of a call that appends to an argument, and the name of that append.
func (o *ownership) grownBy(e *Expr) (*Expr, string) {
	base, call, in := o.growth(e)
	switch {
	case base == nil:
		return nil, ""
	case call == nil:
		return base, checkKey(e)
	}
	return base, growthKey(call, in)
}

// growth is grownBy with the call in place of the name.
func (o *ownership) growth(e *Expr) (base, call *Expr, in place) {
	if e.Op == "append" {
		return e.Args[0], nil, place{}
	}
	call, at := source(e)
	if call.Op != "call" {
		return nil, nil, place{}
	}
	s := o.known[o.p.callee(call.ID)]
	if s == nil || s.results[at] == nil || !s.results[at].owned || len(s.results[at].from) != 1 {
		return nil, nil, place{}
	}
	for in, cut := range s.results[at].from {
		if !cut {
			return o.p.part(call.Args[in.index], in.path), call, in
		}
	}
	return nil, nil, place{}
}

func growthKey(call *Expr, in place) string {
	return checkKey(call) + strconv.Itoa(in.index) + in.path
}

// fromElement returns the list that holds the slice from which e comes by
// appends only, the field of its elements, and those appends. The list is nil if
// there is none.
func (o *ownership) fromElement(e *Expr) (list *Expr, path string, made map[string]bool) {
	for base := e; ; { // Most slices have no such list, and the names take time.
		if x, _ := source(base); x.Op == "read" {
			break
		}
		if base, _, _ = o.growth(base); base == nil {
			return nil, "", nil
		}
	}
	made = map[string]bool{}
	for {
		if base, at := source(e); base.Op == "read" {
			return base.Args[0], at.path, made
		}
		base, key := o.grownBy(e)
		if base == nil {
			return nil, "", nil
		}
		made[key] = true
		e = base
	}
}

// trace finds out how e was made. With kept set, e is what a visit of the loop
// leaves in a slot. An argument is not separate there, because the next visit
// can use it again.
func (l *elementLists) trace(e *Expr, kept bool) (*listTrace, error) {
	t := &listTrace{separate: true, roots: map[string]bool{}, direct: map[place]bool{}, inputs: map[place]bool{}, contains: map[string]bool{}}
	return t, l.follow(e, kept, t)
}

func (l *elementLists) follow(e *Expr, kept bool, t *listTrace) error {
	o := l.o
	if err := o.charge(); err != nil {
		return err
	}
	switch e.Op {
	case "const", "make":
		return nil
	case "list":
		for _, x := range e.Args {
			l.element(x, nil, t)
		}
		return nil
	case "append":
		base, tail := e.Args[0], e.Args[1]
		if from := l.moved(e); from != nil && kept && l.inLoop {
			source, at := source(from.Args[0])
			t.inputs[at], t.roots[checkKey(from.Args[0])] = true, true
			t.separate = t.separate && !l.spent[at] && source.Op == "arg"
			return l.follow(base, kept, t)
		}
		if removes(base, tail) {
			return l.follow(base, kept, t)
		}
		if err := l.follow(base, kept, t); err != nil {
			return err
		}
		if base.Op != "const" && tail.Op != "const" && tail.Op != "list" {
			t.separate = false // Both parts can have the same slice.
		}
		return l.follow(tail, kept, t)
	case "put":
		l.element(e.Args[2], elementsAt(e.Args[0], e.Args[1]), t)
		return l.follow(e.Args[0], kept, t)
	case "substring", sortedList:
		return l.follow(e.Args[0], kept, t)
	}
	base, at := source(e)
	switch base.Op {
	case "slot":
		t.separate = t.separate && l.slots[at]
		maps.Copy(t.inputs, l.from[at])
	case "arg":
		t.separate = t.separate && !(l.inLoop && (kept || l.taken(at)))
		t.inputs[at], t.direct[at] = true, true
	case "call":
		s := o.known[o.p.callee(base.ID)]
		if s == nil || s.separate[at] == nil {
			t.separate = false
			return nil
		}
		for in := range s.separate[at] {
			if s.raised[in] {
				t.contains[growthKey(base, in)] = true
			}
			if err := l.follow(o.p.part(base.Args[in.index], in.path), kept, t); err != nil {
				return err
			}
		}
	default:
		t.separate = false
		return nil
	}
	t.roots[checkKey(e)] = true
	return nil
}

// moved returns the read of an element that e appends to a slot, if every visit of
// the loop appends another one, as in
//
//	for _, r := range rows {
//		if r.ok { kept = append(kept, r) }
//	}
//
// Then no two elements of the new list have the same slices.
func (l *elementLists) moved(e *Expr) *Expr {
	p, list := l.o.p, e.Args[0]
	from := movedElement(p, e)
	if from == nil || list.Op != "slot" {
		return nil
	}
	index, offset, ok := slotOffset(from.Args[1])
	if !ok {
		return nil
	}
	only := everyNext(p.Step, func(n *Node) bool {
		next, step, ok := slotOffset(n.Values[index])
		if !ok || next != index || step < 0 {
			return false
		}
		v := n.Values[list.ID]
		if v.Op != "append" || checkKey(v.Args[0]) != checkKey(list) {
			return true // It has no new element, or it is not separate.
		}
		other := movedElement(p, v)
		if other == nil || step == 0 || checkKey(other.Args[0]) != checkKey(from.Args[0]) {
			return false
		}
		i, k, ok := slotOffset(other.Args[1])
		return ok && i == index && k == offset
	})
	if !only {
		return nil
	}
	return from
}

// movedElement returns the element of another list that e appends, if that has
// all slices of the new element, each in the same field.
func movedElement(p *Program, e *Expr) *Expr {
	if e.Args[1].Op != "list" || len(e.Args[1].Args) != 1 {
		return nil
	}
	x := e.Args[1].Args[0]
	var from *Expr
	for _, path := range p.slicePlaces(x.Type) {
		read, at := source(p.part(x, path))
		if read.Op != "read" || at.path != path || from != nil && checkKey(read) != checkKey(from) {
			return nil
		}
		from = read
	}
	return from
}

// slotOffset splits i + c into the number of the slot i and the constant c.
func slotOffset(e *Expr) (slot, offset int, ok bool) {
	if e.Op == "+" {
		if offset, ok = smallConstant(e.Args[1]); !ok {
			return 0, 0, false
		}
		e = e.Args[0]
	}
	return e.ID, offset, e.Op == "slot" && e.Type == "int"
}

// element adds the element x to a list. It replaces the element that each
// expression in old describes.
func (l *elementLists) element(x *Expr, old []*Expr, t *listTrace) {
	p := l.o.p
	for _, path := range p.slicePlaces(x.Type) {
		e, was := p.part(x, path), map[string]bool{}
		for _, y := range old {
			was[checkKey(p.part(y, path))] = true
		}
		if l.o.noSpare(e) {
			continue
		}
		for !was[checkKey(e)] {
			base, key := l.o.grownBy(e)
			if base == nil {
				t.separate = false
				break
			}
			t.contains[key] = true
			e = base
		}
	}
}

// elementsAt lists expressions for the element of the list e at index i.
func elementsAt(e, i *Expr) (out []*Expr) {
	for {
		out = append(out, indexedRead(e, i))
		if e.Op != "put" {
			return out
		}
		j := e.Args[1]
		if checkKey(j) == checkKey(i) {
			return append(out, e.Args[2])
		}
		if i.Op != "const" || j.Op != "const" {
			return out
		}
		e = e.Args[0]
	}
}

// removes reports whether an append of tail to base takes elements out of one
// list, as append(xs[:i], xs[i+1:]...) does.
func removes(base, tail *Expr) bool {
	if base.Op != "substring" || tail.Op != "substring" || checkKey(base.Args[0]) != checkKey(tail.Args[0]) {
		return false
	}
	from, to := tail.Args[1], base.Args[2]
	return checkKey(from) == checkKey(to) || from.Op == "+" && checkKey(from.Args[0]) == checkKey(to) && from.Args[1].Op == "const" && from.Args[1].Value == "1"
}

// taken reports whether an append in the loop may already have used the slices
// in the elements of an input.
func (l *elementLists) taken(at place) bool {
	if l.spent[at] {
		return true
	}
	for slot, separate := range l.slots {
		if separate && l.from[slot][at] {
			return true
		}
	}
	return false
}

// checkElementAppends checks every append to a slice in an element of a list, and
// finds the results that are separate.
func (o *ownership) checkElementAppends() error {
	p := o.p
	l := &elementLists{o: o, slots: map[place]bool{}, from: map[place]map[place]bool{}, spent: map[place]bool{}}
	for i, t := range p.Slots {
		for _, path := range p.nestedPlaces(t) {
			l.slots[place{i, path}], l.from[place{i, path}] = true, map[place]bool{}
		}
	}
	for i, t := range p.Results {
		for _, path := range p.nestedPlaces(t) {
			o.separate[place{i, path}] = map[place]bool{}
		}
	}
	visit := func(check bool) error {
		for _, n := range []*Node{p.Entry, p.Step} {
			l.inLoop = n == p.Step
			if err := l.path(n, nil, check); err != nil {
				return err
			}
		}
		return nil
	}
	for l.changed = true; l.changed; {
		l.changed = false
		if err := visit(false); err != nil {
			return err
		}
	}
	return visit(true)
}

// path follows each path from n. The appends before n are in past. The first
// visits, without check, only find which slots are separate.
func (l *elementLists) path(n *Node, past []listGrowth, check bool) error {
	if n == nil {
		return nil
	}
	past = past[:len(past):len(past)]
	for _, es := range [][]*Expr{n.Checks, n.Values, {n.Cond}} {
		for _, e := range es {
			if e == nil {
				continue
			}
			if err := l.visit(e, &past, check); err != nil {
				return err
			}
		}
	}
	switch n.Kind {
	case "next":
		if err := l.next(n, past, check); err != nil {
			return err
		}
	case "return":
		if check {
			if err := l.returned(n, past); err != nil {
				return err
			}
		}
	}
	if err := l.path(n.Yes, past, check); err != nil {
		return err
	}
	return l.path(n.No, past, check)
}

// visit finds the appends in e.
func (l *elementLists) visit(e *Expr, past *[]listGrowth, check bool) error {
	o := l.o
	if err := o.charge(); err != nil {
		return err
	}
	for _, a := range e.Args {
		if err := l.visit(a, past, check); err != nil {
			return err
		}
	}
	switch e.Op {
	case "append":
		return l.grow(e.Args[0], checkKey(e), past, check)
	case "call":
		s := o.known[o.p.callee(e.ID)]
		if s == nil {
			return nil
		}
		for in := range s.extends {
			if err := l.grow(o.p.part(e.Args[in.index], in.path), growthKey(e, in), past, check); err != nil {
				return err
			}
		}
		for in := range s.raised {
			list := o.p.part(e.Args[in.index], in.path)
			if err := l.add(list, anyField, nil, growthKey(e, in), past, check); err != nil {
				return err
			}
		}
	}
	return nil
}

// grow adds an append to base, if base comes from an element of a list.
func (l *elementLists) grow(base *Expr, key string, past *[]listGrowth, check bool) error {
	list, path, made := l.o.fromElement(base)
	if list == nil {
		return nil
	}
	return l.add(list, path, made, key, past, check)
}

// add adds an append to the slice at path in an element of list. That slice has the results of the appends in made.
func (l *elementLists) add(list *Expr, path string, made map[string]bool, key string, past *[]listGrowth, check bool) error {
	for _, g := range *past {
		if g.key == key {
			return nil
		}
	}
	t, err := l.trace(list, false)
	if err != nil {
		return err
	}
	names := t.names()
	maps.Copy(names, made)
	if check {
		if !t.separate {
			return errElementAppend
		}
		if slices.ContainsFunc(*past, func(g listGrowth) bool { return g.meets(path) && g.lost(names) }) {
			return errElementLost
		}
		maps.Copy(l.o.raised, t.inputs)
	}
	names[key] = true
	*past = append(*past, listGrowth{key, path, names, t})
	return nil
}

// next checks what the next visit gets.
func (l *elementLists) next(n *Node, past []listGrowth, check bool) error {
	for _, g := range past {
		if l.inLoop {
			if check && len(g.in.direct) != 0 {
				return errElementLost // The next visit can append to the same slice.
			}
			continue
		}
		for in := range g.in.inputs {
			l.spent[in] = true // The visits have not started, so nothing depends on it yet.
		}
	}
	if check {
		return nil
	}
	traces, err := l.traces(n.Values, past, true)
	if err != nil {
		return err
	}
	for at, t := range traces {
		if !l.slots[at] {
			continue
		}
		if !t.separate {
			l.slots[at], l.changed = false, true
		}
		for in := range t.inputs {
			if merge(l.from[at], in, true) {
				l.changed = true
			}
		}
	}
	return nil
}

// returned finds which results are separate.
func (l *elementLists) returned(n *Node, past []listGrowth) error {
	traces, err := l.traces(n.Values, past, false)
	if err != nil {
		return err
	}
	for at, t := range traces {
		if from := l.o.separate[at]; !t.separate {
			l.o.separate[at] = nil
		} else if from != nil {
			maps.Copy(from, t.inputs)
		}
	}
	return nil
}

// traces describes the lists in values. One is separate only if it has the
// results of all appends to its elements, and no other one shares them.
func (l *elementLists) traces(values []*Expr, past []listGrowth, kept bool) (map[place]*listTrace, error) {
	out, held := map[place]*listTrace{}, map[string]int{}
	for i, v := range values {
		for _, path := range l.o.p.nestedPlaces(v.Type) {
			t, err := l.trace(l.o.p.part(v, path), kept)
			if err != nil {
				return nil, err
			}
			out[place{i, path}] = t
			for name := range t.names() {
				held[name]++
			}
		}
	}
	for _, t := range out {
		names := t.names()
		for name := range names {
			t.separate = t.separate && held[name] == 1
		}
		t.separate = t.separate && !slices.ContainsFunc(past, func(g listGrowth) bool { return g.lost(names) })
	}
	return out, nil
}
