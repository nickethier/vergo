package core

import (
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// A place is a slice that a program takes, returns or keeps in a loop: the
// input, result or slot with that index, or a field in it. The path holds the
// index of each field.
type place struct {
	index int
	path  string
}

// origin says what p knows about the slice in a place. The slice is owned when
// p made it or took it from an input, and no other place holds its memory. Its
// memory may be that of the inputs in from. An input maps to true when the slice
// may end before the input does, so that an append overwrites elements.
type origin struct {
	owned bool
	from  map[place]bool
}

// sliceSummary is what a caller needs to know about the slices of a program.
type sliceSummary struct {
	results map[place]*origin
	// extends lists the inputs to which the program may append. The caller must
	// own them, and the call counts as an append to each. An input maps to true
	// when an append may overwrite its elements.
	extends map[place]bool
	// writes lists the inputs in extends whose elements the program may store to.
	writes map[place]bool
	// grown lists the maps in inputs to whose elements the program may append.
	// keeps says which maps in the results a caller may extend in the same way.
	grown map[place]bool
	keeps map[place]*mapOrigin
	// raised lists the inputs of lists for which the program may append to a slice
	// in an element, see element_slices.go. The caller must pass separate lists.
	raised map[place]bool
	// separate has the results that are separate lists, and for each of them the
	// inputs from which it may have elements.
	separate map[place]map[place]bool
	// bounds means that the program or a callee may take s[a:b] with b past the
	// length. The model then panics, but Go allows it up to the capacity.
	bounds bool
	// tracked means that p extends a slice, takes part of one or calls a
	// function that extends one, so the check below must succeed.
	tracked bool
}

// ownership finds the origin of every slot and result, and then checks every
// append and store.
type ownership struct {
	sliceSummary
	p        *Program
	known    map[*Program]*sliceSummary
	budget   int
	slots    map[place]*origin
	reach    map[place]map[place]bool // Inputs whose memory a slot may hold, also when the slot is not owned.
	full     []bool                   // Slots of slices without spare capacity.
	maps     map[place]*mapOrigin     // Maps in slots, see map_slices.go.
	stale    map[string]bool          // Inputs that some path to the next visit overwrites.
	causes   map[string]map[int]bool  // What overwrites them, see filtered_slices.go.
	shown    int                      // Callers see stores to the inputs before this one. The program made the rest.
	lead     map[string]map[string][]int
	tagSlots []bool // see phase
	changed  bool
}

// extension is an append to a slice or a store to one of its elements.
type extension struct{ base, result string }

// history describes what happened on a path. The memory of the slices in stale
// has other elements now. The slots in lost may share memory with a slice that
// was extended and does not come from them, such as when each visit of a loop
// appends to the same input.
type history struct {
	extended []extension
	stale    map[string]bool
	lost     map[string]bool
	grown    []growth // Appends to elements of maps.
	// spoiled has the inputs in stale that the path overwrites itself.
	spoiled map[string]bool
	tags    loopTags // see filtered_slices.go
}

// merge adds what is known about one input.
func merge(m map[place]bool, at place, cut bool) (changed bool) {
	old, ok := m[at]
	m[at] = old || cut
	return !ok || !old && cut
}

// sliceRoot returns the slice whose memory e can share, from which e comes by
// appends, stores and slice expressions. Append to an empty literal gives a new
// slice.
func sliceRoot(e *Expr) *Expr {
	for sharesBase(e) {
		e = e.Args[0]
	}
	return e
}

func sharesBase(e *Expr) bool {
	switch e.Op {
	case "append", "put", "substring", sortedList:
		return e.Args[0].Op != "const"
	}
	return false
}

// slicePlaces lists the paths of the slices in a value of type t, without those
// in the elements of a slice.
func (p *Program) slicePlaces(t string) []string {
	if isSequence(t) {
		return []string{""}
	}
	var out []string
	for i, f := range p.Records[t].Fields {
		for _, path := range p.slicePlaces(f.Type) {
			out = append(out, "."+strconv.Itoa(i)+path)
		}
	}
	return out
}

// part returns the slice in e at path.
func (p *Program) part(e *Expr, path string) *Expr {
	for path != "" {
		n := 1
		for n < len(path) && path[n] != '.' {
			n++
		}
		i, _ := strconv.Atoi(path[1:n])
		path = path[n:]
		if e.Op == "struct" {
			e = e.Args[i]
		} else {
			e = &Expr{Op: "field", Type: p.Records[e.Type].Fields[i].Type, ID: i, Args: []*Expr{e}}
		}
	}
	return e
}

// source splits a slice into the value that holds it and the path to it. For a
// result of a call, it returns the call and the index of the result.
func source(e *Expr) (*Expr, place) {
	var at place
	for e.Op == "field" {
		at.path = "." + strconv.Itoa(e.ID) + at.path
		e = e.Args[0]
	}
	switch e.Op {
	case "arg", "slot":
		at.index = e.ID
	case "extract":
		at.index, e = e.ID, e.Args[0]
	}
	return e, at
}

// checkOwnedSlices checks that a list describes each slice in p. It repeats on
// the IR what the comment at the top of built_slices.go needs: append extends
// only slices that nothing but p can reach, and extends each at most once on a
// path.
func (v *validation) checkOwnedSlices(p *Program) error {
	// Callees have already been visited in this validation. Reuse only
	// their completed summaries. Every occurrence still consumes the IR
	// budget, and the next validation starts with an empty map.
	if v.ownership == nil {
		v.ownership = make(map[*Program]*sliceSummary)
	}
	_, err := p.sliceSummary(v.ownership)
	return err
}

// sliceAssumptions says what p needs from the inputs to which it may append.
func (p *Program) sliceAssumptions(out map[string]string) {
	s, err := p.sliceSummary(map[*Program]*sliceSummary{})
	if err != nil {
		return
	}
	name := assumptionName(p)
	for at, cut := range s.extends {
		input := p.describe(p.part(&Expr{Op: "arg", Type: p.Inputs[at.index], ID: at.index}, at.path))
		text := name + " may append to " + input + " in place. No other slice may reach the memory between its length and its capacity."
		if s.writes[at] {
			text = name + " may change elements of " + input + " in place. No other slice may use its memory."
			if !p.receiverPlace(at) {
				text += " The model does not show the change to the caller."
			}
		} else if cut {
			text = name + " may append to " + input + " after shortening it, which overwrites its elements. No other slice may use its memory. The model does not show the change to the caller."
		}
		out["append."+name+"."+input] = text
	}
	for at := range s.grown {
		input := p.describe(p.part(&Expr{Op: "arg", Type: p.Inputs[at.index], ID: at.index}, at.path))
		out["append."+name+"."+input] = name + " may append to slices in " + input + " in place. Nothing else may reach the memory between the length and the capacity of such a slice, and no two entries may share it."
	}
	for at := range s.raised {
		input := p.describe(p.part(&Expr{Op: "arg", Type: p.Inputs[at.index], ID: at.index}, at.path))
		out["append."+name+"."+input+"[]"] = name + " may append in place to slices in the elements of " + input + ". No other slice may reach the memory between their length and their capacity."
	}
	if s.bounds {
		out["slice_bounds."+name] = "In a slice expression such as s[:n], the model of " + name + " panics when n is past the length. Go allows n up to the capacity, so a panic there may not happen."
	}
}

func newOwnership(p *Program, known map[*Program]*sliceSummary) *ownership {
	return &ownership{p: p, shown: len(p.Inputs), known: known, budget: 1 << 20, slots: map[place]*origin{}, reach: map[place]map[place]bool{}, stale: map[string]bool{}, causes: map[string]map[int]bool{}, full: make([]bool, len(p.Slots)), maps: map[place]*mapOrigin{},
		sliceSummary: sliceSummary{results: map[place]*origin{}, extends: map[place]bool{}, writes: map[place]bool{}, grown: map[place]bool{}, keeps: map[place]*mapOrigin{}, raised: map[place]bool{}, separate: map[place]map[place]bool{}}}
}

func (p *Program) sliceSummary(known map[*Program]*sliceSummary) (*sliceSummary, error) {
	if s := known[p]; s != nil {
		return s, nil
	}
	o := newOwnership(p, known)
	extends := false
	for _, q := range p.Callees {
		s, err := q.sliceSummary(known)
		if err != nil {
			return nil, err
		}
		extends = extends || len(s.extends)+len(s.grown)+len(s.raised) != 0
		o.bounds = o.bounds || s.bounds
	}
	o.tracked = extends || visitExpressions(p, func(e *Expr) bool { return buildsSlice(e) || e.Op == "substring" && isSequence(e.Type) })
	err := o.analyze()
	again := func(other *Program) *ownership {
		q := newOwnership(other, known)
		q.tracked, q.bounds, q.shown = o.tracked, o.bounds, o.shown
		return q
	}
	steady := func(from *ownership) {
		if other, made := from.steadySlots(); other != nil {
			if q := again(other); q.analyze() == nil {
				q.dropInputs(len(p.Inputs), made)
				o, err = q, nil
			}
		}
	}
	if err != nil && o.tracked {
		steady(o)
	}
	if err != nil && o.tracked {
		if other := p.withoutUnread(); other != nil {
			if q := again(other); q.analyze() == nil {
				o, err = q, nil
			} else {
				steady(q)
			}
		}
	}
	if err != nil && o.tracked {
		return nil, err
	} else if err != nil {
		o.results, o.keeps, o.separate = map[place]*origin{}, map[place]*mapOrigin{}, map[place]map[place]bool{} // Callers can only read them.
	}
	known[p] = &o.sliceSummary
	return known[p], nil
}

// dropInputs replaces the inputs from n on, which steadySlots added, by what
// they stand for. Only one result can have the memory of a slice that the program
// makes.
func (o *ownership) dropInputs(n int, made []origin) {
	held := map[int]int{}
	for _, s := range o.results {
		for in := range s.from {
			held[in.index]++
		}
	}
	replace := func(places map[place]bool) {
		for in, cut := range maps.Clone(places) {
			if in.index < n {
				continue
			}
			delete(places, in)
			for from, short := range made[in.index-n].from {
				merge(places, from, cut || short)
			}
		}
	}
	for _, s := range o.results {
		for in := range s.from {
			s.owned = s.owned && (in.index < n || held[in.index] == 1)
		}
		replace(s.from)
	}
	for _, places := range []map[place]bool{o.extends, o.writes, o.grown, o.raised} {
		replace(places)
	}
}

func (o *ownership) analyze() error {
	p := o.p
	if p.HasStorage() || !p.readsLists() || len(p.Blocks) != 0 {
		return fmt.Errorf("slice made in an unsupported context")
	}
	for i, t := range p.Slots {
		for _, path := range p.slicePlaces(t) {
			o.slots[place{i, path}] = &origin{owned: true, from: map[place]bool{}}
			o.reach[place{i, path}] = map[place]bool{}
		}
		o.full[i] = isSequence(t)
		p.eachMap([]*Expr{{Op: "slot", Type: t, ID: i}}, func(at place, _ *Expr) {
			at.index = i
			o.maps[at], o.reach[at] = &mapOrigin{true, map[place]bool{}}, map[place]bool{}
		})
	}
	for i, t := range p.Results {
		for _, path := range p.slicePlaces(t) {
			o.results[place{i, path}] = &origin{owned: true, from: map[place]bool{}}
		}
		p.eachMap([]*Expr{{Op: "arg", Type: t}}, func(at place, _ *Expr) {
			at.index = i
			o.keeps[at] = &mapOrigin{true, map[place]bool{}}
		})
	}
	if len(o.slots)+len(o.results)+len(o.maps)+len(o.keeps) == 0 && !o.tracked {
		return nil
	}
	// Assume that every slot is owned and drop those that are not, until every
	// visit keeps the rest.
	for {
		o.changed = false
		for i, n := range []*Node{p.Entry, p.Step} {
			if err := o.exits(n, i == 1); err != nil {
				return err
			}
		}
		if !o.changed {
			break
		}
	}
	if err := o.appends(p.Entry, false, history{stale: map[string]bool{}, lost: map[string]bool{}, spoiled: map[string]bool{}}); err != nil {
		return err
	}
	// A later visit sees what an earlier one overwrote.
	for known := -1; known != len(o.stale); {
		known = len(o.stale)
		if err := o.appends(p.Step, true, history{stale: maps.Clone(o.stale), lost: map[string]bool{}, spoiled: map[string]bool{}}); err != nil {
			return err
		}
	}
	if o.bounds && p.HasUnwind() {
		return fmt.Errorf("slice expression that may use spare capacity")
	}
	for at := range o.extends {
		if o.sharesArray(at) {
			return refusal{fmt.Errorf("append or store to a slice that may share an array of the same struct"), errStore}
		}
	}
	return o.checkElementAppends()
}

// sharesArray reports whether the slice at an input may be part of an array in
// one of the inputs, as after s.buf = s.arr[:0].
func (o *ownership) sharesArray(at place) bool {
	p := o.p
	t := p.part(&Expr{Op: "arg", Type: p.Inputs[at.index], ID: at.index}, at.path).Type
	return slices.ContainsFunc(p.Inputs, func(input string) bool {
		return p.holds(input, func(array string) bool {
			c, _ := collectionType(array)
			return c.length > 0 && t == "[]"+c.elem
		})
	})
}

func (o *ownership) charge() error {
	if o.budget--; o.budget < 0 {
		return refusal{fmt.Errorf("excessive slice ownership check"), errLimit}
	}
	return nil
}

// origin returns the origin of a slice that sliceRoot returned.
func (o *ownership) origin(root *Expr) origin {
	if sharedList(root) {
		return origin{}
	}
	switch root.Op {
	case "const", "list", "make", "append", "put", "substring", "byte-copy", sortedList, mapList, mapValues:
		return origin{owned: true}
	}
	base, at := source(root)
	switch base.Op {
	case "arg":
		return origin{owned: true, from: map[place]bool{at: false}}
	case "slot":
		if s := o.slots[at]; s != nil {
			return *s
		}
	case "call":
		s := o.known[o.p.callee(base.ID)]
		if s == nil || s.results[at] == nil || !s.results[at].owned {
			return origin{}
		}
		out := origin{owned: true, from: map[place]bool{}}
		for in, cut := range s.results[at].from {
			e := o.p.part(base.Args[in.index], in.path)
			arg := o.origin(sliceRoot(e))
			out.owned = out.owned && arg.owned
			for source, short := range arg.from {
				merge(out.from, source, short || cut || shortened(e))
			}
		}
		return out
	}
	return origin{}
}

// inputs returns the arguments whose memory a slice from a call may share.
func (o *ownership) inputs(root *Expr) (call *Expr, args map[place]*Expr) {
	base, at := source(root)
	if base.Op != "call" {
		return nil, nil
	}
	s := o.known[o.p.callee(base.ID)]
	if s == nil || s.results[at] == nil || !s.results[at].owned {
		return base, nil
	}
	args = map[place]*Expr{}
	for in := range s.results[at].from {
		args[in] = o.p.part(base.Args[in.index], in.path)
	}
	return base, args
}

// exits finds what the slots and results hold at each exit.
func (o *ownership) exits(n *Node, step bool) error {
	if n == nil {
		return nil
	}
	if n.Kind == "branch" {
		if err := o.exits(n.Yes, step); err != nil {
			return err
		}
		return o.exits(n.No, step)
	}
	state := o.results
	if n.Kind == "next" {
		state = o.slots
	} else if n.Kind != "return" {
		return nil
	}
	held := map[string]int{}
	for i, e := range n.Values {
		if err := o.hold(e, false, func(_, root *Expr, inside bool) {
			if !inside {
				held[checkKey(root)]++
			}
		}); err != nil {
			return err
		}
		if n.Kind == "next" && o.full[i] && !o.noSpare(e) {
			o.full[i], o.changed = false, true
		}
	}
	if n.Kind == "next" {
		if err := o.keepMaps(n, o.maps, step); err != nil {
			return err
		}
	} else if err := o.keepMaps(n, o.keeps, step); err != nil {
		return err
	}
	for i, e := range n.Values {
		for _, path := range o.p.slicePlaces(e.Type) {
			s := state[place{i, path}]
			if n.Kind == "next" {
				if err := o.reaches(o.p.part(e, path), o.reach[place{i, path}]); err != nil {
					return err
				}
			}
			if s == nil || !s.owned {
				continue
			}
			owned, err := o.alone(o.p.part(e, path), held, s, false)
			if err != nil {
				return err
			}
			if !owned {
				s.owned, o.changed = false, true
			}
		}
	}
	return nil
}

// reaches adds to in the inputs whose memory e may hold.
func (o *ownership) reaches(e *Expr, in map[place]bool) error {
	return o.hold(e, false, func(_, root *Expr, _ bool) {
		base, at := source(root)
		from := map[place]bool{}
		if base.Op == "arg" {
			from[at] = false
		} else if base.Op == "slot" {
			from = o.reach[at]
		}
		for input := range from {
			if merge(in, input, false) {
				o.changed = true
			}
		}
	})
}

// alone reports whether only one place holds the memory of e, and adds the
// inputs that e comes from to s. The result is short when it may end before e.
func (o *ownership) alone(e *Expr, held map[string]int, s *origin, short bool) (bool, error) {
	if err := o.charge(); err != nil {
		return false, err
	}
	root := sliceRoot(e)
	if root.Op == "const" {
		return true, nil // An empty literal has no memory to share.
	}
	from := o.origin(root)
	if !from.owned || held[checkKey(root)] != 1 {
		return false, nil
	}
	for in, cut := range from.from {
		if merge(s.from, in, cut || short || shortened(e)) {
			o.changed = true
		}
	}
	_, args := o.inputs(root)
	for _, arg := range args {
		if ok, err := o.alone(arg, held, s, true); !ok {
			return false, err
		}
	}
	return true, nil
}

// appends checks every append on each path from n. What came before n on the path
// is in past.
func (o *ownership) appends(n *Node, step bool, past history) error {
	if n == nil {
		return nil
	}
	past = history{slices.Clone(past.extended), maps.Clone(past.stale), maps.Clone(past.lost), slices.Clone(past.grown), maps.Clone(past.spoiled), past.tags}
	// The checks are in the order in which Go runs them.
	for _, e := range n.Checks {
		if err := o.visit(e, &past, true); err != nil {
			return err
		}
	}
	for _, e := range append(slices.Clip(n.Values), n.Cond) {
		if e == nil {
			continue
		}
		if err := o.visit(e, &past, false); err != nil {
			return err
		}
	}
	for _, e := range n.Values {
		if err := o.current(e, past); err != nil {
			return err
		}
	}
	if n.Kind == "next" {
		maps.Copy(o.stale, past.spoiled)
	}
	if err := o.storedGrowth(n, step, past); err != nil {
		return err
	}
	tags := past.tags
	past.tags = tags.with(n.Cond, true)
	if err := o.appends(n.Yes, step, past); err != nil {
		return err
	}
	past.tags = tags.with(n.Cond, false)
	return o.appends(n.No, step, past)
}

// current checks that no slice in e has been overwritten.
func (o *ownership) current(e *Expr, past history) error {
	var stale bool
	if err := o.hold(e, true, func(e, _ *Expr, inside bool) {
		if inside {
			return // Go has read the element by now.
		}
		for e.Op == "substring" {
			if hi := e.Args[2]; hi.Op == "const" && hi.Value == "0" {
				return // It has no elements.
			}
			e = e.Args[0]
		}
		if e.Op == "const" {
			return // Neither does this one.
		}
		stale = stale || past.stale[checkKey(e)]
	}); err != nil {
		return err
	}
	if err := o.hold(e, false, func(_, root *Expr, _ bool) { stale = stale || past.lost[checkKey(root)] }); err != nil {
		return err
	}
	if stale {
		return refusal{fmt.Errorf("use of elements that an earlier append or store may have overwritten"), errStale}
	}
	return nil
}

// visit checks e and what it is computed from. Go runs e at this point of the
// path if now is set. Otherwise e is the value of an earlier check, or it needs
// none.
func (o *ownership) visit(e *Expr, past *history, now bool) error {
	if err := o.charge(); err != nil {
		return err
	}
	for _, a := range e.Args {
		if err := o.visit(a, past, false); err != nil {
			return err
		}
	}
	switch e.Op {
	case "len", "substring", "struct", "field", "extract":
		// These do not look at the elements.
	default:
		if now || !requiresCheck(e) {
			for i, a := range e.Args {
				if e.Op == "read" && i == 0 && o.ahead(e, past) {
					continue
				}
				if err := o.current(a, *past); err != nil {
					return err
				}
			}
		}
	}
	if e.Op == "call" {
		s := o.known[o.p.callee(e.ID)]
		if s == nil {
			return nil
		}
		for in := range s.writes {
			for from := range o.origin(sliceRoot(o.p.part(e.Args[in.index], in.path))).from {
				o.writes[from] = true
			}
		}
		for in, cut := range s.extends {
			result, op := checkKey(e)+strconv.Itoa(in.index)+in.path, "append"
			if o.p.callee(e.ID).sorts() {
				op = "put"
			}
			if list, _, _ := o.fromElement(o.p.part(e.Args[in.index], in.path)); list != nil && !cut && op == "append" {
				continue // checkElementAppends covers it.
			}
			if err := o.apart(op, e, in, result, cut, *past); err != nil {
				return err
			}
			// The callee may append to this argument.
			if err := o.extend(op, o.p.part(e.Args[in.index], in.path), nil, result, cut, past); err != nil {
				return err
			}
		}
		for in := range s.grown {
			if err := o.grow(growth{o.p.part(e.Args[in.index], in.path), e}, past); err != nil {
				return err
			}
		}
		return nil
	}
	if !isSequence(e.Type) {
		return nil
	}
	switch e.Op {
	case "append", "put", sortedList:
		if m := elementGrowth(e); m != nil {
			return o.grow(growth{m, e}, past)
		}
		if list, _, _ := o.fromElement(e.Args[0]); list != nil && e.Op == "append" {
			return nil // checkElementAppends covers it.
		}
		var tail *Expr
		if e.Op == "append" {
			tail = e.Args[1]
		}
		return o.extend(e.Op, e.Args[0], tail, checkKey(e), false, past)
	case "substring":
		o.bounds = o.bounds || !withinLength(e) && !o.noSpare(e.Args[0])
	}
	return nil
}

// apart checks that a call may append to the argument at in without changing its
// other arguments. The callee was checked as if they shared nothing.
func (o *ownership) apart(op string, call *Expr, in place, result string, cut bool, past history) error {
	after := history{slices.Clone(past.extended), map[string]bool{}, map[string]bool{}, slices.Clone(past.grown), map[string]bool{}, past.tags}
	if err := o.extend(op, o.p.part(call.Args[in.index], in.path), nil, result, cut, &after); err != nil {
		return err
	}
	for i, arg := range call.Args {
		if o.p.mapSlices(arg.Type) {
			if err := o.current(arg, after); err != nil {
				return err
			}
		}
		for _, path := range o.p.mapPlaces(arg.Type) {
			if err := o.current(o.p.part(arg, path), after); err != nil {
				return err
			}
		}
		for _, path := range o.p.slicePlaces(arg.Type) {
			if (place{i, path}) == in {
				continue
			}
			if err := o.current(o.p.part(arg, path), after); err != nil {
				return err
			}
		}
	}
	return nil
}

// toEnd reports whether e is a slice expression that keeps the last element.
func toEnd(e *Expr) bool {
	hi := e.Args[2]
	return hi.Op == "len" && checkKey(hi.Args[0]) == checkKey(e.Args[0])
}

// withinLength reports whether the upper bound of a slice expression is at most
// the length, or negative.
func withinLength(e *Expr) bool {
	hi := e.Args[2]
	if hi.Op == "-" && hi.Args[1].Op == "const" && !strings.HasPrefix(hi.Args[1].Value, "-") {
		hi = hi.Args[0]
	}
	return hi.Op == "const" && hi.Value == "0" || hi.Op == "len" && checkKey(hi.Args[0]) == checkKey(e.Args[0])
}

// shortened reports whether e may end before the slice that sliceRoot returns.
func shortened(e *Expr) bool {
	for ; sharesBase(e); e = e.Args[0] {
		if e.Op == "substring" && !toEnd(e) {
			return true
		}
	}
	return false
}

// receiverPlace reports whether at is in the receiver of a method that changes it.
func (p *Program) receiverPlace(at place) bool { return p.WritableReceiver && at.index == 0 }

// extend checks an append of tail to base or a store to it, and adds it to the
// path. A nil tail can be anything. Overwrites means that a callee may also change
// elements of base.
func (o *ownership) extend(op string, base, tail *Expr, result string, overwrites bool, past *history) error {
	root := sliceRoot(base)
	from := o.origin(root)
	// The caller sees a store to the elements of an argument. Only the final
	// state of a receiver shows it.
	shown := func() bool {
		for in := range from.from {
			if !o.p.receiverPlace(in) && in.index < o.shown {
				return false
			}
		}
		return true
	}
	if !from.owned || op == "put" && !shown() {
		if op == "put" || overwrites {
			op = "store" // An append to a shorter part writes over elements too.
		}
		return refusal{fmt.Errorf("%s to a slice that something else may reach", op), errSharedSlice}
	}
	if op == "append" && (base.Op == "const" || base.Op == "list" && !overwrites) {
		// It has no spare capacity, so append copies it. A callee that shortens
		// it first writes over its elements. If the append may add nothing, the
		// result is the same slice, and no store to it may follow.
		if base.Op == "list" && !(tail != nil && tail.Op == "list" && len(tail.Args) != 0) {
			past.extended = append(past.extended, extension{checkKey(base), result})
		}
		return nil
	}
	overwrites = overwrites || op == "put" || op == sortedList || shortened(base)
	for in, cut := range from.from {
		if op == "put" || op == sortedList {
			o.writes[in] = true
		}
		merge(o.sliceSummary.extends, in, cut || overwrites)
		if cut || overwrites {
			key := checkKey(o.p.part(&Expr{Op: "arg", Type: o.p.Inputs[in.index], ID: in.index}, in.path))
			past.stale[key], past.spoiled[key] = true, true
			o.overwrites(key, base, tail)
		}
	}
	if err := o.lose(base, past); err != nil {
		return err
	}
	if err := o.add(base, result, past); err != nil {
		return err
	}
	return o.overwrite(base, overwrites, past)
}

// lose marks the slots that may share memory with base, except those that base
// comes from.
func (o *ownership) lose(base *Expr, past *history) error {
	in, own := map[place]bool{}, map[string]bool{}
	if err := o.reaches(base, in); err != nil {
		return err
	}
	if err := o.hold(base, false, func(_, root *Expr, inside bool) { own[checkKey(root)] = own[checkKey(root)] || !inside }); err != nil {
		return err
	}
	for at, from := range o.reach {
		slot := checkKey(o.p.part(&Expr{Op: "slot", Type: o.p.Slots[at.index], ID: at.index}, at.path))
		for input := range from {
			if _, shared := in[input]; shared && !own[slot] {
				past.lost[slot] = true
			}
		}
	}
	return nil
}

// add records an extension of base. When a call returned base and may have taken
// it from an argument, it extends that argument too.
func (o *ownership) add(base *Expr, result string, past *history) error {
	for {
		if err := o.charge(); err != nil {
			return err
		}
		x := extension{checkKey(base), result}
		for _, y := range past.extended {
			if y.base == x.base && y.result != x.result {
				return fmt.Errorf("two appends to one slice may write the same memory")
			}
		}
		past.extended = append(past.extended, x)
		if base.Op != "substring" {
			break
		}
		// A part of a slice ends at the same place or before it.
		base = base.Args[0]
	}
	call, args := o.inputs(base)
	for in, arg := range args {
		if _, ok := o.known[o.p.callee(call.ID)].extends[in]; ok {
			continue // The call counts as the append to this argument.
		}
		if err := o.add(arg, result, past); err != nil {
			return err
		}
	}
	return nil
}

// overwrite marks every slice that shares the memory of base and came before it,
// if an append to base or a store to it may change their elements.
func (o *ownership) overwrite(base *Expr, changed bool, past *history) error {
	for e := base; ; e = e.Args[0] {
		if err := o.charge(); err != nil {
			return err
		}
		if changed {
			past.stale[checkKey(e)] = true
		}
		if !sharesBase(e) {
			base = e
			break
		}
		changed = changed || e.Op == "substring" && !toEnd(e)
	}
	call, args := o.inputs(base)
	for in, arg := range args {
		cut := o.known[o.p.callee(call.ID)].results[resultPlace(base)].from[in]
		if err := o.overwrite(arg, changed || cut, past); err != nil {
			return err
		}
	}
	return nil
}

func resultPlace(root *Expr) place {
	_, at := source(root)
	return at
}

// noSpare reports whether the capacity of e is known to be its length.
func (o *ownership) noSpare(e *Expr) bool {
	for e.Op == "put" {
		e = e.Args[0]
	}
	switch e.Op {
	case "const", "list":
		return true
	case "make":
		return checkKey(e.Args[0]) == checkKey(e.Args[1])
	case "slot":
		return o.full[e.ID]
	}
	return false
}

// hold calls add with each slice that e can hold and its root, also inside
// structs, in elements and in what a call can return from its arguments. With
// now set, it leaves out the arguments of a call if the call or p extended them
// to make e: e shows what was written, and another append to them is an error.
// Inside means that e has only a slice from an element of the slice, so a store
// to the slice does not change e.
func (o *ownership) hold(e *Expr, now bool, add func(e, root *Expr, inside bool)) error {
	if err := o.charge(); err != nil {
		return err
	}
	if t := e.Type; carried(t) || isArray(t) || t == errorFlag || t == zoneType {
		return nil
	}
	if _, record := o.p.Records[e.Type]; record {
		if e.Op == "struct" {
			return o.holdAll(e.Args, now, add)
		}
		for _, path := range o.p.slicePlaces(e.Type) {
			if err := o.hold(o.p.part(e, path), now, add); err != nil {
				return err
			}
		}
		for _, path := range o.p.mapPlaces(e.Type) {
			if err := o.hold(o.p.part(e, path), now, add); err != nil {
				return err
			}
		}
		return nil
	}
	if o.p.mapSlices(e.Type) {
		return o.holdMap(e, now, add)
	}
	if !isSequence(e.Type) {
		return o.holdAll(e.Args, now, add)
	}
	root := sliceRoot(e)
	add(e, root, false)
	elem, _ := listElem(e.Type)
	nested := o.p.elementSlices(elem)
	extended := false
	for ; e != root; e = e.Args[0] {
		extended = extended || e.Op != "substring"
		if nested {
			if err := o.newParts(e, now, add); err != nil {
				return err
			}
		}
	}
	base, _ := source(root)
	if call, args := o.inputs(root); args != nil {
		for in, arg := range args {
			if _, ok := o.known[o.p.callee(call.ID)].extends[in]; now && (ok || extended) {
				continue
			}
			if err := o.hold(arg, now, add); err != nil {
				return err
			}
		}
		if !nested {
			return nil
		}
	} else if !nested && o.origin(root).owned {
		return nil
	}
	switch base.Op {
	case "read":
		return o.element(base.Args[0], now, add)
	case "call":
		_, args := o.inputs(root)
		return o.passed(base, elem, args, now, add)
	}
	return o.holdAll(base.Args, now, add)
}

// passed is holdAll for the arguments of a call that can put their elements in
// a list of elem, without the slices in done. Only a slice with the type of a
// field in elem can be in an element itself.
func (o *ownership) passed(call *Expr, elem string, done map[place]*Expr, now bool, add func(e, root *Expr, inside bool)) error {
	s := o.known[o.p.callee(call.ID)]
	fields := map[string]bool{}
	o.p.sliceTypes(elem, fields)
	for i, a := range call.Args {
		paths := o.p.slicePlaces(a.Type)
		if len(paths) == 0 {
			if err := o.hold(a, now, add); err != nil {
				return err
			}
			continue
		}
		for _, path := range paths {
			e, visit := o.p.part(a, path), o.element
			changed := false
			if s != nil && now {
				_, changed = s.extends[place{i, path}] // The call has read its elements.
			}
			if known := done[place{i, path}] != nil; known && !now {
				continue // hold has added it.
			} else if !known && !changed && fields[e.Type] {
				visit = o.hold
			}
			if err := visit(e, now, add); err != nil {
				return err
			}
		}
	}
	return nil
}

// sliceTypes adds the types of the slices that a value of type t holds, also in
// elements.
func (p *Program) sliceTypes(t string, out map[string]bool) {
	for _, path := range p.slicePlaces(t) {
		s := p.part(&Expr{Op: "arg", Type: t}, path).Type
		if out[s] {
			continue
		}
		out[s] = true
		if elem, ok := listElem(s); ok {
			p.sliceTypes(elem, out)
		}
	}
}

// element calls add for a slice that is an element of e, or a field of one.
func (o *ownership) element(e *Expr, now bool, add func(e, root *Expr, inside bool)) error {
	root := sliceRoot(e)
	add(e, root, true)
	for ; e != root; e = e.Args[0] {
		if err := o.newParts(e, now, add); err != nil {
			return err
		}
	}
	base, _ := source(root)
	switch base.Op {
	case "read":
		return o.element(base.Args[0], now, add)
	case "call":
		elem, _ := listElem(e.Type)
		return o.passed(base, elem, nil, now, add)
	}
	return o.holdAll(base.Args, now, add)
}

// newParts calls add for the slices in the elements that e adds to its first
// argument. Append copies the elements of its second one.
func (o *ownership) newParts(e *Expr, now bool, add func(e, root *Expr, inside bool)) error {
	if e.Op == "append" {
		if from, _ := source(sliceRoot(e.Args[1])); from.Op != "call" {
			return o.element(e.Args[1], now, add)
		}
	}
	return o.holdAll(e.Args[1:], now, add)
}

func (o *ownership) holdAll(es []*Expr, now bool, add func(e, root *Expr, inside bool)) error {
	for _, e := range es {
		if err := o.hold(e, now, add); err != nil {
			return err
		}
	}
	return nil
}
