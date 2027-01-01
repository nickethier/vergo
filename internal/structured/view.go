// Package structured checks fixed-layout storage transitions over symbolic
// scalar terms. These model obligations confer no production source verdict.
package structured

import (
	"errors"

	"github.com/nickethier/vergo/internal/logic"
)

var ErrUnsupported = errors.New("unsupported storage operation")

// A View is a slice header relative to a one-based allocation identity.
// Zero identifies nil. Equal contents do not imply equal identities.
type View struct {
	Object           uint32
	Offset, Len, Cap int
}

func (v View) Validate(size int) error {
	// Subtract after checking order to avoid overflowing Offset + Cap.
	if size < 0 || v.Offset < 0 || v.Offset > size || v.Len < 0 || v.Len > v.Cap ||
		v.Cap > size-v.Offset || v.Object == 0 && size != 0 {
		return ErrUnsupported
	}
	return nil
}

// Index resolves an element against the visible length, never spare capacity.
func (v View) Index(i, size int) (int, error) {
	if v.Validate(size) != nil || v.Object == 0 || i < 0 || i >= v.Len {
		return 0, ErrUnsupported
	}
	return v.Offset + i, nil
}

// RangeChecks describes one iteration over a validated slice header. The
// ordered inputs are identity, offset, length, capacity, backing size and
// range index. The loop must independently establish the header invariant
// and the loop guard. No precondition assumes the resulting physical index.
func RangeChecks(width uint8) ([]logic.Located, error) {
	if width != 32 && width != 64 {
		return nil, ErrUnsupported
	}
	word := logic.BV64
	if width == 32 {
		word = logic.BV32
	}
	s := logic.Spec{Width: width, Inputs: []logic.Sort{word, word, word, word, word, word}}
	for i := range s.Inputs {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Arg, Sort: word, Value: uint64(i)})
	}
	const (
		id = iota
		offset
		length
		capacity
		size
		index
	)
	add := func(op logic.Op, t logic.Sort, args ...uint32) uint32 {
		s.Nodes = append(s.Nodes, logic.Node{Op: op, Sort: t, Args: args})
		return uint32(len(s.Nodes) - 1)
	}
	zero := add(logic.Const, word)
	// On unsigned words, 0 < id means non-nil and size ≤ 0 means
	// empty backing. Ordered comparisons keep both in the arithmetic fragment.
	nonNil := add(logic.Lt, logic.Bool, zero, id)
	s.Assumptions = []uint32{
		add(logic.Le, logic.Bool, offset, size),
		add(logic.Le, logic.Bool, capacity, add(logic.Sub, word, size, offset)),
		add(logic.Le, logic.Bool, length, capacity),
		add(logic.Or, logic.Bool, nonNil, add(logic.Le, logic.Bool, size, zero)),
		add(logic.Lt, logic.Bool, index, length),
	}
	physical := add(logic.Add, word, offset, index)
	var out []logic.Located
	for _, check := range []struct {
		site string
		root uint32
	}{
		{"non-nil", nonNil},
		{"no-wrap", add(logic.Le, logic.Bool, offset, physical)},
		{"bounds", add(logic.Lt, logic.Bool, physical, size)},
	} {
		s.Conclusion = check.root
		o, err := logic.New(s)
		if err != nil {
			return nil, err
		}
		out = append(out, logic.Located{Claim: o, Origin: logic.Origin{Program: "slice.range", Site: check.site}})
	}
	return out, nil
}
