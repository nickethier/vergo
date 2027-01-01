package structured

import (
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/logic"
)

// Object is a flat record in declaration order or a homogeneous array
// (Fields nil). Values index a common immutable logical expression DAG.
// Copying a record or array copies its terms into a distinct allocation.
type Object struct {
	Fields []string
	Values []uint32
}

// Place names a field on a pointer, or an element through a slice header.
// Its zero value cannot be dereferenced.
type Place struct {
	view  View
	field string
	index int
}

func Field(object uint32, name string) Place {
	return Place{view: View{Object: object}, field: name, index: -1}
}

func Element(v View, i int) Place { return Place{view: v, index: i} }

// Cell is a resolved address. Two accesses alias iff their cells compare
// equal within this snapshot, even when reached through different views.
type Cell struct {
	Object uint32
	Slot   int
}

type Heap []Object

func (h Heap) Resolve(p Place) (Cell, error) {
	id := p.view.Object
	if id == 0 || uint64(id) > uint64(len(h)) {
		return Cell{}, ErrUnsupported
	}
	obj := h[id-1]
	if p.field != "" && len(obj.Fields) == len(obj.Values) {
		i := slices.Index(obj.Fields, p.field)
		if i >= 0 && !slices.Contains(obj.Fields[i+1:], p.field) {
			return Cell{id, i}, nil
		}
	}
	if p.field == "" && obj.Fields == nil {
		if i, err := p.view.Index(p.index, len(obj.Values)); err == nil {
			return Cell{id, i}, nil
		}
	}
	return Cell{}, ErrUnsupported
}

type Write struct {
	Target Place
	Value  uint32
}

// Transition compares an observed post-state with a simultaneous write
// log. Frame is the independently supplied set of writable places. Every
// write must be authorized, including writes that leave a value unchanged.
// Distinct write targets may read one another's original values. Reject
// duplicate targets rather than guessing assignment order.
type Transition struct {
	Before, After Heap
	Frame         []Place
	Writes        []Write
}

// Obligations generates one required equality per physical cell, including
// every untouched field and the invisible prefix and tail of a window.
// The caller supplies a validated source site and the pre-state term DAG
// with its path assumptions. All returned claims are required. This method
// does not infer the frame or establish the path assumptions.
func (t Transition) Obligations(at logic.Origin, s logic.Spec) ([]logic.Located, error) {
	if at.Program == "" || at.Site == "" || len(t.Before) == 0 || len(t.Before) != len(t.After) || len(s.Dependencies) != 0 {
		return nil, ErrUnsupported
	}
	if max(len(t.Before), len(t.Writes), len(t.Frame), len(s.Inputs), len(s.Assumptions), len(s.Nodes)+1) > logic.MaxItems {
		return nil, logic.ErrLimit
	}
	byID := func(id uint32) bool { return uint64(id) < uint64(len(s.Nodes)) }
	count := 0
	// Bound cumulative work for term validation and projection lookup.
	const maxWork = 1 << 20
	for i, obj := range t.Before {
		post := t.After[i]
		if len(obj.Values) > logic.MaxItems-count {
			return nil, logic.ErrLimit
		}
		count += len(obj.Values)
		if (obj.Fields == nil) != (post.Fields == nil) || len(obj.Values) != len(post.Values) ||
			(obj.Fields != nil && (len(obj.Fields) != len(obj.Values) || len(obj.Fields) == 0)) ||
			!slices.Equal(obj.Fields, post.Fields) {
			return nil, ErrUnsupported
		}
		names := map[string]bool{}
		for j, id := range obj.Values {
			out := post.Values[j]
			if !byID(id) || !byID(out) || s.Nodes[id].Sort != s.Nodes[out].Sort {
				return nil, ErrUnsupported
			}
			if obj.Fields == nil {
				if s.Nodes[id].Sort != s.Nodes[obj.Values[0]].Sort {
					return nil, ErrUnsupported
				}
			} else {
				name := obj.Fields[j]
				if name == "" || names[name] {
					return nil, ErrUnsupported
				}
				names[name] = true
			}
		}
	}
	if count == 0 {
		return nil, ErrUnsupported
	}
	if len(s.Nodes)+len(s.Inputs)+len(s.Assumptions)+len(t.Frame)+len(t.Writes)+1 > maxWork/count {
		return nil, logic.ErrLimit
	}
	allowed := map[Cell]bool{}
	for _, p := range t.Frame {
		c, err := t.Before.Resolve(p)
		if err != nil {
			return nil, err
		}
		allowed[c] = true
	}
	updates := map[Cell]uint32{}
	for _, w := range t.Writes {
		c, err := t.Before.Resolve(w.Target)
		if err != nil {
			return nil, err
		}
		if _, dup := updates[c]; dup || !allowed[c] || !byID(w.Value) {
			return nil, ErrUnsupported
		}
		updates[c] = w.Value
	}
	s.Nodes = slices.Clip(s.Nodes)
	var checks []logic.Located
	budget := logic.MaxBytes
	for i, obj := range t.Before {
		for j, old := range obj.Values {
			c := Cell{uint32(i + 1), j}
			want, ok := updates[c]
			if !ok {
				want = old
			}
			site := logic.Origin{Program: at.Program, Site: fmt.Sprintf("%s/object%d/slot%d", at.Site, c.Object, j)}
			goal := s
			goal.Conclusion = uint32(len(s.Nodes))
			goal.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{t.After[i].Values[j], want}})
			claim, err := logic.New(goal)
			if err != nil {
				return nil, err
			}
			budget -= len(claim.Bytes()) + len(site.Program) + len(site.Site)
			if budget < 0 {
				return nil, logic.ErrLimit
			}
			checks = append(checks, logic.Located{Claim: claim, Origin: site})
		}
	}
	return checks, nil
}
