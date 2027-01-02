// Package heldmaps takes a map from a field of a struct and then changes the
// field. The map that the code took stays nil, or stays not nil.
package heldmaps

type shop struct{ Stock map[string]int }

func count(b bool) int {
	if b {
		return 1
	}
	return 0
}

type two struct {
	A, B map[string]int
	In   shop
	P    *shop
}
type big struct {
	Xs    []int
	Stock map[string]int
	N     int
}

func set(s *shop, n int)            { s.Stock = map[string]int{"k": n} }
func clr(s *shop)                   { s.Stock = nil }
func (s *shop) set(n int)           { s.Stock = map[string]int{"k": n} }
func (s *shop) get() map[string]int { return s.Stock }
func (s *shop) lazy(k string) int {
	m := s.Stock
	if m == nil {
		s.Stock = map[string]int{}
	}
	s.Stock[k]++
	return len(m)
}
func full(n int) shop  { return shop{Stock: map[string]int{"k": n}} }
func b2(a, b bool) int { return count(a)*2 + count(b) }

func A1(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return b2(m == nil, v.Stock == nil)
}
func A2(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{}
	return b2(m == nil, v.Stock == nil)
}
func A3(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = make(map[string]int)
	return b2(m == nil, v.Stock == nil)
}
func A4(n int) int { v := full(n); m := v.Stock; v.Stock = nil; return b2(m == nil, v.Stock == nil) }
func A5(n int) int {
	v := shop{Stock: map[string]int{"k": n}}
	m := v.Stock
	v.Stock = nil
	return b2(m == nil, v.Stock == nil)
}
func A6(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return len(m)*2 + len(v.Stock)
}
func A7(n int) int  { v := shop{}; m := v.Stock; set(&v, n); return b2(m == nil, v.Stock == nil) }
func A8(n int) int  { v := shop{}; m := v.Stock; v.set(n); return b2(m == nil, v.Stock == nil) }
func A9(n int) int  { v := full(n); m := v.Stock; clr(&v); return b2(m == nil, v.Stock == nil) }
func A10(n int) int { v := shop{}; m := v.get(); v.set(n); return b2(m == nil, v.Stock == nil) }
func A11(n int) int {
	v := shop{}
	w := v
	v.Stock = map[string]int{"k": n}
	return b2(w.Stock == nil, v.Stock == nil)
}
func A12(n int) int { v := shop{}; w := v; v.set(n); return b2(w.Stock == nil, v.Stock == nil) }
func A13(n int) int {
	v := &shop{}
	w := *v
	v.Stock = map[string]int{"k": n}
	return b2(w.Stock == nil, v.Stock == nil)
}
func A14(n int) int {
	v := &shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return b2(m == nil, v.Stock == nil)
}
func A15(n int) int {
	v := shop{}
	m := v.Stock
	if n > 2 {
		v.Stock = map[string]int{"k": n}
	}
	return b2(m == nil, v.Stock == nil)
}
func A16(n int) int {
	v := shop{}
	m := v.Stock
	for i := range n & 3 {
		v.Stock = map[string]int{"k": i}
	}
	return b2(m == nil, v.Stock == nil)
}
func A17(n int) int {
	v := shop{}
	r := 0
	for i := range n & 3 {
		m := v.Stock
		v.Stock = map[string]int{"k": i}
		r = r*4 + b2(m == nil, v.Stock == nil)
	}
	return r
}
func A18(n int) int {
	v := two{}
	m := v.A
	v.A = map[string]int{"k": n}
	v.B = m
	return b2(v.A == nil, v.B == nil)
}
func A19(n int) int {
	v := two{A: map[string]int{"k": n}}
	v.A, v.B = v.B, v.A
	return b2(v.A == nil, v.B == nil)
}
func A20(n int) int {
	v := two{}
	m := v.In.Stock
	v.In.Stock = map[string]int{"k": n}
	return b2(m == nil, v.In.Stock == nil)
}
func A21(n int) int {
	v := two{}
	m := v.In
	v.In = full(n)
	return b2(m.Stock == nil, v.In.Stock == nil)
}
func A22(n int) int {
	v := two{P: &shop{}}
	m := v.P.Stock
	v.P.Stock = map[string]int{"k": n}
	return b2(m == nil, v.P.Stock == nil)
}
func A23(n int) int {
	v := shop{}
	old := v.Stock == nil
	v.Stock = map[string]int{"k": n}
	return b2(old, v.Stock == nil)
}
func A24(n int) int { v := shop{}; return v.lazy("a")*3 + v.lazy("a") }
func A25(n int) int {
	v := shop{}
	defer func() { v.Stock = nil }()
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return b2(m == nil, v.Stock == nil)
}
func A26(n int) int {
	var m map[string]int
	o := m
	m = map[string]int{"k": n}
	return b2(o == nil, m == nil)
}
func A27(n int) int { m := map[string]int{"k": n}; o := m; m = nil; return b2(o == nil, m == nil) }
func A28(n int) int {
	m := map[string]int{"k": n}
	o := m
	func() { m = nil }()
	return b2(o == nil, m == nil)
}
func A29(n int) int {
	var a [2]map[string]int
	o := a[0]
	a[0] = map[string]int{"k": n}
	return b2(o == nil, a[0] == nil)
}
func A30(n int) int {
	vs := []shop{{}, {}}
	o := vs[0].Stock
	vs[0].Stock = map[string]int{"k": n}
	return b2(o == nil, vs[0].Stock == nil)
}
func A31(n int) int {
	vs := []shop{{}, full(n)}
	vs[0], vs[1] = vs[1], vs[0]
	return b2(vs[0].Stock == nil, vs[1].Stock == nil)
}
func A32(v shop, n int) int {
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return b2(m == nil, v.Stock == nil)
}
func A33(v *shop, n int) int {
	if v == nil {
		return 9
	}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	return b2(m == nil, v.Stock == nil)
}
func A34(v shop, n int) int {
	m := v.Stock
	v.Stock = nil
	return b2(m == nil, v.Stock == nil) + len(m)*4
}
func A35(v shop, w shop) int {
	m := v.Stock
	v.Stock = w.Stock
	return b2(m == nil, v.Stock == nil) + len(m)*4
}
func A36(n int) int {
	v := big{}
	m, x := v.Stock, v.Xs
	v.Stock = map[string]int{"k": n}
	v.Xs = []int{n}
	return b2(m == nil, x == nil)
}
func A37(n int) int { v := big{Xs: []int{n}}; x := v.Xs; v.Xs = nil; return b2(x == nil, v.Xs == nil) }
func A38(n int) int { v := shop{}; m := v.Stock; v = full(n); return b2(m == nil, v.Stock == nil) }
func A39(n int) int { v := full(n); m := v.Stock; v = shop{}; return b2(m == nil, v.Stock == nil) }
func A40(n int) (r int) {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	if m == nil {
		r = 1
	}
	if v.Stock != nil {
		r += 2
	}
	return
}
func A41(n int) map[string]int { v := shop{}; m := v.Stock; v.Stock = map[string]int{"k": n}; return m }
func A42(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	if n > 5 {
		m["a"] = 1
	}
	return len(m)
}
func A43(n int) int { v := full(n); m := v.Stock; v.Stock = nil; m["z"] = 1; return len(m) }
func A44(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	w := shop{Stock: m}
	return b2(w.Stock == nil, v.Stock == nil)
}
func A45(n int) int             { v := shop{}; m := v.Stock; v.Stock = map[string]int{"k": n}; return nilc(m) }
func nilc(m map[string]int) int { return count(m == nil) }
