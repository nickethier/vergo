package handed

// Copies and other new memory that a function returns.
import (
	"maps"
	"slices"
)

type crate struct {
	ID   int
	Tags []string
}
type buyer interface {
	Save(xs []int) error
	Rows(rs []crate) error
	Map(m map[string]int) error
	Strs(ss []string) error
	Ptr(r *crate) error
}

func CopyA1(s buyer, xs []int) (n int) {
	_ = s.Save(slices.Clone(xs))
	for _, x := range xs {
		n += x
	}
	return
}
func CopyA2(s buyer, xs []int) (n int) {
	ys := slices.Clone(xs)
	_ = s.Save(ys)
	for _, x := range ys {
		n += x
	}
	return
}
func CopyA3(s buyer, m map[string]int) (n int) { _ = s.Map(maps.Clone(m)); return m["a"] }
func newIds(xs []int) []int {
	var out []int
	for _, x := range xs {
		if x > 1 {
			out = append(out, x)
		}
	}
	return out
}
func CopyA4(s buyer, xs []int) (n int) {
	_ = s.Save(newIds(xs))
	if len(xs) > 0 {
		return xs[0]
	}
	return
}
func newSame(xs []int) []int {
	if len(xs) > 2 {
		return xs
	}
	return nil
}
func CopyA5(s buyer, xs []int) (n int) {
	_ = s.Save(newSame(xs))
	if len(xs) > 0 {
		return xs[0]
	}
	return
}
func newGrow(xs []int) []int { return append(xs, 1) }
func CopyA6(s buyer, xs []int) (n int) {
	ys := append([]int{}, xs...)
	_ = s.Save(newGrow(ys))
	if len(ys) > 0 {
		return ys[0]
	}
	return
}
func CopyA7(s buyer, xs []int) (n int) {
	ys := newGrow(append([]int{}, xs...))
	_ = s.Save(xs)
	return ys[0]
}
func newTwo(xs []int) ([]int, []int)   { ys := append([]int{4}, xs...); return ys, ys[:1] }
func CopyA8(s buyer, xs []int) (n int) { a, b := newTwo(xs); _ = s.Save(a); return b[0] }
func CopyA9(s buyer, xs []int) (n int) { a, b := newTwo(xs); _ = s.Save(b); return a[0] }
func newParts(xs []int) ([]int, []int) { return append([]int{4}, xs...), append([]int{5}, xs...) }
func CopyB1(s buyer, xs []int) (n int) { a, b := newParts(xs); _ = s.Save(a); return b[0] }
func CopyB2(s buyer, xs []int) (n int) {
	ys := append(xs[:0:0], xs...)
	_ = s.Save(ys)
	if len(xs) > 0 {
		return xs[0]
	}
	return
}
func CopyB3(s buyer, xs []int) (n int) {
	if len(xs) == 0 {
		return
	}
	ys := append(xs[:1:1], 2)
	_ = s.Save(ys)
	return xs[0]
}
func CopyB4(s buyer, xs []int) (n int) {
	if len(xs) == 0 {
		return
	}
	ys := xs[:0:0]
	_ = s.Save(ys)
	return xs[0]
}
func newTags(r crate) []string { return r.Tags }
func CopyB5(s buyer, a string) string {
	r := crate{Tags: []string{a}}
	_ = s.Strs(newTags(r))
	return r.Tags[0]
}
func newMk(a string) crate            { return crate{Tags: []string{a}} }
func CopyB6(s buyer, a string) string { r := newMk(a); _ = s.Strs(r.Tags); return r.Tags[0] }
func newMkp(a string, n int) *crate   { return &crate{ID: n, Tags: []string{a}} }
func CopyB7(s buyer, a string) int    { r := newMkp(a, 2); q := newMkp(a, 3); _ = s.Ptr(r); return q.ID }
func CopyB8(s buyer, a string) string {
	r := newMkp(a, 2)
	q := newMkp(a, 3)
	_ = s.Strs(r.Tags)
	return q.Tags[0]
}
func CopyB9(s buyer, a string, n int) int {
	r := newMkp(a, 2)
	q := newMkp(a, 3)
	if n > 2 {
		q = r
	}
	_ = s.Ptr(r)
	return q.ID
}
func CopyC1(s buyer, xs []int) (n int) {
	ys := newIds(xs)
	for i := range 3 {
		_ = s.Save(ys)
		if len(ys) > i {
			n += ys[i]
		}
		ys = newIds(xs)
	}
	return
}
func CopyC2(s buyer, xs []int) (n int) {
	ys := newIds(xs)
	for i := range 3 {
		zs := newIds(xs)
		if len(ys) > i {
			n += ys[i]
		}
		_ = s.Save(zs)
		ys = zs
	}
	return
}
