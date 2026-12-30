// Package compact has slices.CompactFunc twice: Go's own code, in compact.go, and
// the shorter code that Vergo puts in its place, here. One rule holds for both, so
// they return the same. The test in this directory makes compact.go again from the
// installed Go release, and fails if a single character differs. It also explains
// each change.
//
// slices.Compact is the same code with == in place of the comparison. The test
// checks that too.
package compact

// S stands for any slice. Neither function looks into an element: they only move
// elements and pass them to the comparison. So an element can be the position of
// another one in a list, and what holds for numbers holds for any elements.
type S = []uint32

// related is the comparison. It looks a and b up in a table that has a row of the
// given width for each a, and can hold any answers. Outside the table it says no.
func related(a, b uint32, rel []bool, width uint32) bool {
	at := uint64(a)*uint64(width) + uint64(b)
	return at < uint64(len(rel)) && rel[at]
}

// Short is the code that Vergo uses instead of slices.CompactFunc. After the first
// line, it is the text in internal/core/slice_sources.go, except for the name old.
// TestCompactShort there compares the two.
func Short(s S, rel []bool, width uint32) S {
	eq := func(a, b uint32) bool { return related(a, b, rel, width) }
	old := append(S(nil), s...)
	s = s[:0]
	for i, x := range old {
		if i == 0 || !eq(x, old[i-1]) {
			s = append(s, x)
		}
	}
	return s
}
