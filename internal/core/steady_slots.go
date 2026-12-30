package core

import (
	"maps"
	"slices"
	"strconv"
	"strings"
)

// A loop keeps every value that it needs in a slot, also one that no visit
// changes, such as xs in
//
//	parts := strings.Split(s, ",")
//	kept := parts[:0]
//	for _, p := range parts { ... kept = append(kept, p) ... }
//
// Here two slots hold the same memory. That is right, because parts is only
// read, but the check of slice_ownership.go wants one place for each slice that
// something extends. So it can look at another form of the program, where such a
// slot is gone: the loop uses the argument that the slot always holds. Several
// loops can use one slot for different things, so this is decided for each. A slice
// that the program gets before the loop becomes an argument for this.

// steady describes a slot that always holds the same slice.
type steady struct {
	at   place
	from *Expr           // an argument, or a part of one
	in   map[string]bool // the loops in which this is so
}

// steadySlots returns the program without the slots that always hold the same
// slice, and what each new argument stands for. It returns nil if there are none.
func (o *ownership) steadySlots() (*Program, []origin) {
	p := o.p
	if p.Entry == nil || p.Step == nil {
		return nil, nil
	}
	enters, visits, uses := o.ways()
	if len(enters) == 0 {
		return nil, nil
	}
	q := *p
	q.Inputs = slices.Clone(p.Inputs)
	made := map[string]*Expr{} // what becomes an argument
	var new []origin
	var replaced []*Expr // the arguments of calls that return their memory
	var found []steady
	for i, t := range p.Slots {
		for _, path := range p.slicePlaces(t) {
			first, in := o.steadyIn(place{i, path}, enters, visits, uses)
			if first == nil {
				continue
			}
			key := checkKey(first)
			if base, _ := source(first); base.Op == "arg" {
				found = append(found, steady{place{i, path}, first, in})
				continue
			}
			if made[key] == nil {
				from, ok := o.ownMemory(first)
				if !ok {
					continue
				}
				_, args := o.inputs(first)
				for _, e := range args {
					replaced = append(replaced, sliceRoot(e))
				}
				new = append(new, from)
				made[key] = &Expr{Op: "arg", Type: first.Type, ID: len(q.Inputs)}
				q.Inputs = append(q.Inputs, first.Type)
			}
			found = append(found, steady{place{i, path}, made[key], in})
		}
	}
	if len(found) == 0 {
		return nil, nil
	}
	q.Entry = o.withoutSlots(p.Entry, nil, true, found, made)
	q.Step = o.withoutSlots(p.Step, nil, false, found, nil)
	for _, e := range replaced {
		if x := made[checkKey(e)]; x != nil {
			e = x
		}
		if q.mentions(q.Entry, e) || q.mentions(q.Step, e) {
			return nil, nil // Two names for one slice are too many.
		}
	}
	return &q, new
}

// ownMemory returns the origin of e if e is a slice that the program makes or
// gets from a call, and whose elements hold no slices.
func (o *ownership) ownMemory(e *Expr) (origin, bool) {
	if o.p.nestedList(e.Type) {
		return origin{}, false
	}
	base, _ := source(e)
	if sharedList(base) {
		return origin{}, false
	}
	switch base.Op {
	case "list", "make":
		return origin{owned: true}, true
	case "append": // to nil
		return origin{owned: true}, base.Args[0].Op == "const"
	case "call":
		from := o.origin(e)
		return from, from.owned && o.checked(o.p.Entry, checkKey(base), false)
	}
	return origin{}, false
}

// checked reports whether every way from n to the loop has the check with that
// key. It then stays in the program, with what it does to its arguments.
func (o *ownership) checked(n *Node, key string, before bool) bool {
	if n == nil {
		return true
	}
	before = before || slices.ContainsFunc(n.Checks, func(e *Expr) bool { return checkKey(e) == key })
	return (n.Kind != "next" || before) && o.checked(n.Yes, key, before) && o.checked(n.No, key, before)
}

// mentions reports whether the tree at n uses the slice e, or a struct with it,
// outside a call that is a check.
func (p *Program) mentions(n *Node, e *Expr) bool {
	if n == nil {
		return false
	}
	base, at := source(e)
	key := checkKey(base)
	var uses func(x *Expr) bool
	uses = func(x *Expr) bool {
		if x == nil {
			return false
		}
		if from, to := source(x); checkKey(from) == key {
			return to.index == at.index && (strings.HasPrefix(to.path, at.path) || strings.HasPrefix(at.path, to.path))
		}
		return slices.ContainsFunc(x.Args, uses)
	}
	for _, x := range n.Checks {
		if x.Op != "call" && uses(x) {
			return true
		}
	}
	return slices.ContainsFunc(n.Values, uses) || uses(n.Cond) || p.mentions(n.Yes, e) || p.mentions(n.No, e)
}

func everyNext(n *Node, holds func(*Node) bool) bool {
	if n == nil {
		return true
	}
	if n.Kind == "next" && !holds(n) {
		return false
	}
	return everyNext(n.Yes, holds) && everyNext(n.No, holds)
}

// way is one way to a visit: the values that it gets, and the loops from which
// it can come.
type way struct {
	to     string
	from   []string
	values []*Expr
}

// slotUse is a place in a visit that uses slots, and the loops that can get there.
type slotUse struct {
	slots map[int]bool
	from  []string
}

// ways lists the ways into the loops, those from one visit to the next, and the
// uses of slots.
func (o *ownership) ways() (enters, visits []way, uses []slotUse) {
	loops := map[string]bool{}
	eachNext(o.p.Entry, nil, func(n *Node, _ loopTags) {
		enters = append(enters, way{to: o.phase(n), values: n.Values})
		loops[o.phase(n)] = true
	})
	eachNext(o.p.Step, nil, func(n *Node, _ loopTags) { loops[o.phase(n)] = true })
	eachNext(o.p.Step, nil, func(n *Node, tags loopTags) {
		visits = append(visits, way{o.phase(n), tags.fitting(loops), n.Values})
	})
	var walk func(n *Node, tags loopTags)
	walk = func(n *Node, tags loopTags) {
		if n == nil {
			return
		}
		use := slotUse{map[int]bool{}, tags.fitting(loops)}
		var find func(e *Expr)
		find = func(e *Expr) {
			if e != nil && e.Op == "slot" {
				use.slots[e.ID] = true
			} else if e != nil {
				for _, a := range e.Args {
					find(a)
				}
			}
		}
		for _, e := range slices.Concat(n.Checks, n.Values, []*Expr{n.Cond}) {
			find(e)
		}
		uses = append(uses, use)
		walk(n.Yes, tags.with(n.Cond, true))
		walk(n.No, tags.with(n.Cond, false))
	}
	walk(o.p.Step, nil)
	return enters, visits, uses
}

// steadyIn returns what a slot holds during a loop that never changes it, and
// the loops for which this is so.
func (o *ownership) steadyIn(at place, enters, visits []way, uses []slotUse) (*Expr, map[string]bool) {
	p := o.p
	slot := checkKey(p.part(&Expr{Op: "slot", Type: p.Slots[at.index], ID: at.index}, at.path))
	first := p.part(enters[0].values[at.index], at.path)
	key, in := checkKey(first), map[string]bool{}
	for _, w := range enters {
		in[w.to] = true
	}
	for _, w := range visits {
		in[w.to] = true
	}
	for _, w := range enters {
		if checkKey(p.part(w.values[at.index], at.path)) != key {
			delete(in, w.to)
		}
	}
	for n := -1; n != len(in); {
		n = len(in)
		for _, w := range visits {
			outside := func(loop string) bool { return !in[loop] }
			if checkKey(p.part(w.values[at.index], at.path)) != slot || slices.ContainsFunc(w.from, outside) {
				delete(in, w.to)
			}
		}
		for _, u := range uses {
			if u.slots[at.index] && slices.ContainsFunc(u.from, func(loop string) bool { return !in[loop] }) {
				for _, loop := range u.from {
					delete(in, loop) // This code is for all of them.
				}
			}
		}
	}
	if len(in) == 0 {
		return nil, nil
	}
	return first, in
}

// withoutSlots copies the tree at n. It replaces the slots in found by what they
// hold, and the expressions in made by the new arguments.
func (o *ownership) withoutSlots(n *Node, tags loopTags, entry bool, found []steady, made map[string]*Expr) *Node {
	if n == nil {
		return nil
	}
	p := o.p
	whole := map[int]*Expr{}
	for _, s := range found {
		if entry || !slices.ContainsFunc(slices.Collect(maps.Keys(s.in)), tags.fits) {
			continue
		}
		t := p.Slots[s.at.index]
		if whole[s.at.index] == nil {
			whole[s.at.index] = &Expr{Op: "slot", Type: t, ID: s.at.index}
		}
		whole[s.at.index] = p.withPart(whole[s.at.index], s.at.path, s.from)
	}
	var change func(e *Expr) *Expr
	change = func(e *Expr) *Expr {
		if e == nil {
			return nil
		}
		if len(made) != 0 && isSequence(e.Type) {
			if x := made[checkKey(e)]; x != nil {
				return x
			}
		}
		if e.Op == "slot" && whole[e.ID] != nil {
			return whole[e.ID]
		}
		if len(made) != 0 && e.Op != "struct" {
			// A struct from a call holds the slice without naming it.
			out := e
			for _, path := range p.slicePlaces(e.Type) {
				if x := made[checkKey(p.part(e, path))]; x != nil && path != "" {
					out = p.withPart(out, path, x)
				}
			}
			if out != e {
				return out
			}
		}
		if len(e.Args) == 0 {
			return e
		}
		out := *e
		out.Args = make([]*Expr, len(e.Args))
		for i, a := range e.Args {
			out.Args[i] = change(a)
		}
		if out.Op == "field" && out.Args[0].Op == "struct" {
			return out.Args[0].Args[out.ID]
		}
		return &out
	}
	all := func(es []*Expr) []*Expr {
		out := make([]*Expr, len(es))
		for i, e := range es {
			out[i] = change(e)
		}
		return out
	}
	m := *n
	m.Checks, m.Values, m.Cond = all(n.Checks), all(n.Values), change(n.Cond)
	for i, e := range n.Checks {
		if len(made) != 0 && e.Op == "call" {
			made := *e // It runs here. Only the uses of its result change.
			made.Args = all(e.Args)
			m.Checks[i] = &made
		}
	}
	if n.Kind == "next" {
		for _, s := range found {
			if i := s.at.index; s.in[o.phase(n)] {
				m.Values[i] = p.withPart(m.Values[i], s.at.path, &Expr{Op: "const", Type: s.from.Type, Value: "[]"})
			}
		}
	}
	m.Yes = o.withoutSlots(n.Yes, tags.with(n.Cond, true), entry, found, made)
	m.No = o.withoutSlots(n.No, tags.with(n.Cond, false), entry, found, made)
	return &m
}

// withPart returns e with x at path.
func (p *Program) withPart(e *Expr, path string, x *Expr) *Expr {
	if path == "" {
		return x
	}
	fields := p.Records[e.Type].Fields
	out := &Expr{Op: "struct", Type: e.Type, Args: make([]*Expr, len(fields))}
	at, rest, _ := strings.Cut(path[1:], ".")
	if rest != "" {
		rest = "." + rest
	}
	for i := range fields {
		name := strconv.Itoa(i)
		out.Args[i] = p.part(e, "."+name)
		if name == at {
			out.Args[i] = p.withPart(out.Args[i], rest, x)
		}
	}
	return out
}

// withoutUnread returns the program without the slices in slots that no visit
// reads. A loop can keep one after another check has replaced its uses, and the
// struct of shared_state.go keeps every variable to the end. Nothing can see what
// memory such a slice has. It returns nil if there is none.
func (p *Program) withoutUnread() *Program {
	if p.Entry == nil || p.Step == nil {
		return nil
	}
	read := map[place]bool{}
	mark := func(at place) {
		for _, path := range p.slicePlaces(p.Slots[at.index]) {
			if path == at.path || strings.HasPrefix(path, at.path+".") || strings.HasPrefix(at.path, path+".") {
				read[place{at.index, path}] = true
			}
		}
	}
	var use func(e *Expr)
	use = func(e *Expr) {
		if e == nil {
			return
		}
		if base, at := source(e); base.Op == "slot" {
			mark(at)
			return
		}
		for _, a := range e.Args {
			use(a)
		}
	}
	// keep looks at the value that the place at gets for the next visit.
	var keep func(at place, e *Expr)
	keep = func(at place, e *Expr) {
		if isSequence(e.Type) {
			if read[at] {
				use(e)
			}
			return
		}
		if _, record := p.Records[e.Type]; !record {
			use(e)
			return
		}
		if base, from := source(e); e.Op == "struct" || base.Op == "slot" {
			for _, path := range p.slicePlaces(e.Type) {
				if base.Op == "slot" && read[place{at.index, at.path + path}] {
					mark(place{from.index, from.path + path})
				}
			}
			if e.Op == "struct" {
				for i, a := range e.Args {
					keep(place{at.index, at.path + "." + strconv.Itoa(i)}, a)
				}
			}
			return
		}
		use(e)
	}
	var walk func(n *Node)
	walk = func(n *Node) {
		if n == nil {
			return
		}
		for _, e := range slices.Concat(append(slices.Clone(n.OnFailure), n.Checks)...) {
			use(e)
		}
		use(n.Cond)
		for _, s := range slices.Concat(p.ReceiverStores, n.ReceiverStores) {
			use(s.Value)
		}
		for i, e := range n.Values {
			if n.Kind == "next" {
				keep(place{index: i}, e)
			} else {
				use(e)
			}
		}
		walk(n.Yes)
		walk(n.No)
	}
	for last := -1; last != len(read); {
		last = len(read)
		walk(p.Step)
	}
	var unread []place
	for i, t := range p.Slots {
		for _, path := range p.slicePlaces(t) {
			if !read[place{i, path}] {
				unread = append(unread, place{i, path})
			}
		}
	}
	if len(unread) == 0 {
		return nil
	}
	var change func(n *Node) *Node
	change = func(n *Node) *Node {
		if n == nil {
			return nil
		}
		m := *n
		if n.Kind == "next" {
			m.Values = slices.Clone(n.Values)
			for _, at := range unread {
				t := p.part(&Expr{Op: "slot", Type: p.Slots[at.index], ID: at.index}, at.path).Type
				m.Values[at.index] = p.withPart(m.Values[at.index], at.path, &Expr{Op: "const", Type: t, Value: "[]"})
			}
		}
		m.Yes, m.No = change(n.Yes), change(n.No)
		return &m
	}
	q := *p
	q.Entry, q.Step = change(p.Entry), change(p.Step)
	return &q
}
