// Package insert is Go's slices.Insert, in a form that Vergo can read. The file
// insert.go is made from Go's own source. The test in this directory makes it again
// from the installed Go release, and fails if a single character differs.
//
// A slice is a part of an array, and two slices can be parts of the same array.
// Insert takes care of this: the new elements can be elements of the slice itself.
// Vergo knows the elements of a slice, but not where they are. So the copy says it:
//
//   - The list mem is the memory: every array that the call can reach, one after
//     the other. A slice is a part of mem, with its place, length and capacity. If s
//     and v are in different arrays, their parts of mem have nothing in common.
//   - s[i:] and s[:j] are s.from(i) and s.to(j). These panic where Go does.
//   - copy(to, from) is move. It takes the elements of from as they are before the
//     call, as Go promises for slices that overlap.
//   - append to a slice that is full puts the result in a new array, at the end of
//     mem. This is grow. If there is room, append writes behind the slice, see join.
//     Go can make the new array larger than needed. Then only the capacity of the
//     result is different, which nothing here looks at afterwards.
//   - A function that writes to a slice returns the new memory.
//   - Go's overlaps compares addresses. Here it compares places in mem, which are
//     addresses divided by the size of an element. Two slices in different arrays
//     have no place in common, in Go as here.
//   - The elements are uint64. The code never looks at an element. It only moves
//     them, so it does the same for every type.
//
// Everything else is as in Go: the order of the steps, what is copied where, and the
// three reversals that exchange two neighboring parts.
package insert

import "slices"

// part is a slice whose first element is mem[at].
type part struct{ at, len, cap int }

func (s part) from(i int) part {
	if i < 0 || i > s.len {
		panic("slice bounds out of range")
	}
	return part{s.at + i, s.len - i, s.cap - i}
}

func (s part) to(j int) part {
	if j < 0 || j > s.cap {
		panic("slice bounds out of range")
	}
	return part{s.at, j, s.cap}
}

// move is copy(to, from).
func move(mem []uint64, to, from part) []uint64 {
	n := min(to.len, from.len)
	next := append([]uint64(nil), mem[:to.at]...)
	next = append(next, mem[from.at:from.at+n]...)
	return append(next, mem[to.at+n:]...)
}

// grow is append(s, make([]uint64, n)...), if s has no room for n elements.
func grow(mem []uint64, s part, n int) ([]uint64, part) {
	next := append([]uint64(nil), mem...)
	next = append(next, mem[s.at:s.at+s.len]...)
	next = append(next, make([]uint64, n)...)
	return next, part{len(mem), s.len + n, s.len + n}
}

// join is append(s, v...).
func join(mem []uint64, s, v part) ([]uint64, part) {
	n := s.len
	if n+v.len > s.cap {
		mem, s = grow(mem, s, v.len)
	} else {
		s = s.to(n + v.len)
	}
	return move(mem, s.from(n), v), s
}

// swap exchanges two elements.
func swap(mem []uint64, i, j int) []uint64 {
	next := append([]uint64(nil), mem...)
	next[i], next[j] = mem[j], mem[i]
	return next
}

// Short is slices.Insert on a new list with the elements of s. When Vergo translates
// it, it puts its own shorter code in the place of Go's, as it does for every rule.
// See internal/core/slice_sources.go. A proof about Short is about that code.
func Short(s []uint64, i int, v []uint64) []uint64 {
	return slices.Insert(append([]uint64(nil), s...), i, v...)
}
