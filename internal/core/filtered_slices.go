package core

import (
	"slices"
	"strconv"
)

// A filter can write its result over its input, as in
//
//	kept := xs[:0]
//	for _, x := range xs {
//		if ok(x) {
//			kept = append(kept, x)
//		}
//	}
//
// Every append writes over an element of xs, so the elements that the loop read
// before are gone. Those from len(kept) on are still there. The code here shows
// that len(kept) is at most the index that a visit reads: kept starts empty, and
// each visit that appends one element also moves the index by at least one.
// Later uses of xs stay errors.

// overwrites notes that an append of tail to base writes over elements of the
// input with that key, or that something else does if tail is nil.
func (o *ownership) overwrites(key string, base, tail *Expr) {
	if o.causes[key] == nil {
		o.causes[key] = map[int]bool{}
	}
	cause := -1
	if base.Op == "slot" && tail != nil && tail.Op == "list" && len(tail.Args) == 1 {
		cause = base.ID
	}
	o.causes[key][cause] = true
}

// ahead reports whether read gets an element of an input that no earlier visit
// of the loop has overwritten.
func (o *ownership) ahead(read *Expr, past *history) bool {
	list, index, offset := read.Args[0], read.Args[1], 0
	base, _ := source(list)
	key := checkKey(list)
	if base.Op != "arg" || past.spoiled[key] || len(o.causes[key]) == 0 {
		return false
	}
	if index.Op == "+" {
		n, ok := smallConstant(index.Args[1])
		if !ok {
			return false
		}
		index, offset = index.Args[0], n
	}
	if index.Op != "slot" || index.Type != "int" {
		return false
	}
	for kept := range o.causes[key] {
		if kept < 0 {
			return false
		}
		for phase, lead := range o.leads(key, kept) {
			if past.tags.fits(phase) && lead[index.ID]+offset < 0 {
				return false
			}
		}
	}
	return true
}

// A program with several loops keeps the number of the current one in slots of
// type bool. tags has the values of these slots, as far as they are known.
type loopTags map[int]bool

// with adds what a branch on cond says.
func (t loopTags) with(cond *Expr, value bool) loopTags {
	if cond == nil || cond.Op != "slot" || cond.Type != "bool" {
		return t
	}
	out := loopTags{cond.ID: value}
	for id, v := range t {
		if id != cond.ID {
			out[id] = v
		}
	}
	return out
}

// fits reports whether phase, a digit for each slot, can have these values.
func (t loopTags) fits(phase string) bool {
	for id, value := range t {
		if id < len(phase) && phase[id] != '-' && phase[id] != tagDigit(value) {
			return false
		}
	}
	return true
}

// fitting lists the phases among loops that can have these values.
func (t loopTags) fitting(loops map[string]bool) (out []string) {
	for phase := range loops {
		if t.fits(phase) {
			out = append(out, phase)
		}
	}
	return out
}

// phase names the loop whose next visit n starts, with a digit for each slot that
// holds a tag.
func (o *ownership) phase(n *Node) string {
	if o.tagSlots == nil {
		o.tagSlots = make([]bool, len(o.p.Slots))
		for i := range o.tagSlots {
			o.tagSlots[i] = o.constantTag(i)
		}
	}
	phase := make([]byte, len(n.Values))
	for i, v := range n.Values {
		phase[i] = '-'
		if o.tagSlots[i] {
			phase[i] = tagDigit(v.Value == "true")
		}
	}
	return string(phase)
}

func tagDigit(value bool) byte {
	if value {
		return '1'
	}
	return '0'
}

const noLead = -64

// leads finds how far each slot of type int is ahead of the number of elements
// in the slot kept, at least, at the start of a visit. The slot kept starts as
// an empty part of list. The result has an entry for each loop. It repeats the
// steps of the program until they change nothing, and gives up below noLead.
func (o *ownership) leads(list string, kept int) map[string][]int {
	key := list + strconv.Itoa(kept)
	if known := o.lead[key]; known != nil {
		return known
	}
	p := o.p
	out := map[string][]int{}
	changed := false
	join := func(n *Node, lead func(slot int) int) {
		phase := o.phase(n)
		at := out[phase]
		if at == nil {
			at, changed = slices.Repeat([]int{1 << 20}, len(p.Slots)), true
			out[phase] = at
		}
		for i := range p.Slots {
			if d := max(lead(i), noLead); d < at[i] {
				at[i], changed = d, true
			}
		}
	}
	eachNext(p.Entry, nil, func(n *Node, _ loopTags) {
		first := n.Values[kept]
		empty := first.Op == "substring" && checkKey(first.Args[0]) == list && zero(first.Args[1]) && zero(first.Args[2])
		join(n, func(i int) int {
			if c, ok := smallConstant(n.Values[i]); ok && empty {
				return c
			}
			return noLead
		})
	})
	for changed {
		changed = false
		eachNext(p.Step, nil, func(n *Node, tags loopTags) {
			elements, added := n.Values[kept], 0
			if elements.Op == "append" && elements.Args[1].Op == "list" && len(elements.Args[1].Args) == 1 {
				elements, added = elements.Args[0], 1
			}
			var from [][]int
			for phase, lead := range out {
				if tags.fits(phase) {
					from = append(from, slices.Clone(lead))
				}
			}
			if len(from) == 0 {
				return // No visit gets here yet.
			}
			join(n, func(i int) int {
				e, step := n.Values[i], 0
				if e.Op == "+" {
					c, ok := smallConstant(e.Args[1])
					if !ok {
						return noLead
					}
					e, step = e.Args[0], c
				}
				if e.Op != "slot" || e.Type != "int" || elements.Op != "slot" || elements.ID != kept {
					return noLead
				}
				least := 1 << 20
				for _, lead := range from {
					if lead[e.ID] <= noLead {
						return noLead
					}
					least = min(least, lead[e.ID]+step-added)
				}
				return least
			})
		})
	}
	if o.lead == nil {
		o.lead = map[string]map[string][]int{}
	}
	o.lead[key] = out
	return out
}

// constantTag reports whether every way into a visit sets the slot to a constant.
func (o *ownership) constantTag(slot int) bool {
	constant := func(n *Node) bool { return n.Values[slot].Op == "const" }
	return o.p.Slots[slot] == "bool" && everyNext(o.p.Entry, constant) && everyNext(o.p.Step, constant)
}

// eachNext calls visit for each way to the next visit, with what the branches on
// that way say about the tags.
func eachNext(n *Node, tags loopTags, visit func(*Node, loopTags)) {
	if n == nil {
		return
	}
	if n.Kind == "next" {
		visit(n, tags)
	}
	eachNext(n.Yes, tags.with(n.Cond, true), visit)
	eachNext(n.No, tags.with(n.Cond, false), visit)
}

func smallConstant(e *Expr) (int, bool) {
	if e.Op != "const" || e.Type != "int" {
		return 0, false
	}
	n, err := strconv.ParseInt(e.Value, 10, 16)
	return int(n), err == nil
}

func zero(e *Expr) bool { return e.Op == "const" && e.Value == "0" }
