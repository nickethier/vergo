// Differential checks of return, panic presence and all caller-visible cells.
package main

import (
	"fmt"
	"slices"

	fx "example.org/goleanspike"
)

type view struct{ alloc, off, n, cap int }
type heap [3][]uint64 // 0=nil, 1 and 2 are distinct allocations
func fresh(n int) heap {
	h := heap{nil, make([]uint64, n), make([]uint64, n)}
	for i := range n {
		h[1][i] = uint64(i + 1)
		h[2][i] = uint64(i + 5)
	}
	return h
}
func (v view) get(h heap) []uint64 { return h[v.alloc][v.off : v.off+v.n : v.off+v.cap] }
func same(h, k heap) bool          { return slices.Equal(h[1], k[1]) && slices.Equal(h[2], k[2]) }
func views(n, id int) []view {
	var vs []view
	for i := 0; i <= n; i++ {
		for j := i; j <= n; j++ {
			for k := j; k <= n; k++ {
				vs = append(vs, view{id, i, j - i, k - i})
			}
		}
	}
	return vs
}

type result struct {
	value    uint64
	panicked bool
}

func native(a, b []uint64) (r result) {
	defer func() {
		if recover() != nil {
			r.panicked = true
		}
	}()
	r.value = fx.AppendRead(a, b)
	return
}

// If append allocates, no new reference survives the discarded result.
func model(h heap, a, b view, write bool) result {
	if write && a.n < a.cap {
		h[a.alloc][a.off+a.n] = 9
	}
	if b.n == 0 {
		return result{panicked: true}
	}
	return result{value: h[b.alloc][b.off]}
}

func appendProbe() {
	var total, panics, full, spare, changedReads, unchangedReads, disjoint, badDisjoint, lostOnPanic int
	for n := 0; n <= 4; n++ {
		// One nil descriptor per position, plus all valid non-nil full-slice expressions.
		as := append([]view{{}}, views(n, 1)...)
		bs := append(append([]view{{}}, views(n, 1)...), views(n, 2)...)
		for _, a := range as {
			for _, b := range bs {
				h, k, p := fresh(n), fresh(n), fresh(n)
				got := native(a.get(h), b.get(h))
				want := model(k, a, b, true)
				pure := model(p, a, b, false)
				if got != want || !same(h, k) {
					panic(fmt.Sprint("K7 disagreement ", a, b))
				}
				total++
				if got.panicked {
					panics++
				}
				bad := got != pure || !same(h, p)
				if a.cap == a.n {
					full++
					if bad {
						panic("full view lift unsound")
					}
				} else {
					spare++
					if got.panicked {
						lostOnPanic++
					} else if got != pure {
						changedReads++
					} else {
						unchangedReads++
					}
					if !bad {
						panic("poison value collided")
					}
				}
				if b.n > 0 && a.alloc == b.alloc && (a.n == 0 || a.off+a.n <= b.off || b.off+b.n <= a.off) {
					disjoint++
					if bad {
						badDisjoint++
					}
				}
			}
		}
	}
	fmt.Printf("K7 total=%d heap_mismatch=0 panic=%d full_safe=%d spare_unsafe=%d changed_read=%d same_read_changed_memory=%d write_before_panic=%d\n", total, panics, full, spare, changedReads, unchangedReads, lostOnPanic)
	fmt.Printf("K7 same_allocation_disjoint_lengths_b_nonempty=%d unsafe_drop=%d\n", disjoint, badDisjoint)
	for _, capA := range []int{1, 2} {
		x := []uint64{1, 2}
		r := fx.AppendRead(x[:1:capA], x[1:])
		fmt.Printf("K7 cap=%d return=%d heap=%v\n", capA, r, x)
	}
	x := []uint64{1}
	fmt.Printf("K7 minimum return=%d heap=%v\n", fx.AppendRead(x[:0], x), x)
}
func touchProbe() {
	var count, shared, valueErrors int
	for n := 1; n <= 4; n++ {
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				for _, v := range []uint64{0, 10, ^uint64(0)} {
					x, y := make([]uint64, n), make([]uint64, n)
					for k := range n {
						x[k], y[k] = v, v
					}
					r := fx.Touch(&x[i], &x[j])
					y[i]++
					if r != y[j] || !slices.Equal(x, y) {
						panic("K6 mismatch")
					}
					count++
					if i == j {
						shared++
					}
					if r != v {
						valueErrors++
					}
				}
			}
		}
	}
	fmt.Printf("K6 total=%d heap_mismatch=0 shared=%d independent_read_errors=%d\n", count, shared, valueErrors)
}
func twiceProbe() {
	for _, c := range []struct {
		name       string
		fn         func([]uint64) []uint64
		shouldFail bool
	}{
		{"Twice", fx.Twice, false}, {"Renamed", Renamed, false}, {"WrongDest", WrongDest, true}, {"Leaks", Leaks, true}, {"Discards", Discards, false}, {"Reuses", Reuses, true},
	} {
		total, bad := 0, 0
		check := func(src, back []uint64) {
			total++
			leaked = nil
			old := slices.Clone(back)
			want := make([]uint64, len(src))
			for i, v := range src {
				want[i] = v + v
			}
			out := c.fn(src)
			ok := out != nil && len(out) == cap(out) && slices.Equal(out, want) && slices.Equal(back, old) && leaked == nil
			for i := range out {
				out[i] ^= 1
			}
			if !ok || !slices.Equal(back, old) {
				bad++
			}
		}
		check(nil, nil)
		for n := 0; n <= 4; n++ {
			for _, v := range views(n, 1) {
				h := fresh(n)
				check(v.get(h), h[1])
			}
		}
		x := []uint64{^uint64(0)}
		check(x, x)
		fmt.Printf("K5 %s total=%d violations=%d\n", c.name, total, bad)
		if (bad > 0) != c.shouldFail {
			panic("K5 control")
		}
	}
}
func main() {
	guards("../../fixtures/cases.go", map[string]string{"Twice": "lift-fresh-local", "Touch": "outside-shape", "AppendRead": "outside-shape"})
	guards("candidates.go", map[string]string{"Renamed": "lift-fresh-local", "WrongDest": "unknown-destination", "Leaks": "extra-effect-or-escape", "Discards": "extra-effect-or-escape", "Reuses": "no-fresh-allocation"})
	twiceProbe()
	touchProbe()
	appendProbe()
}
