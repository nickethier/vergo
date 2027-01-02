package heldmaps

type rows struct {
	R map[string]map[string]int
	N int
}
type deep struct {
	In two
	Ls []shop
}

func C1(n int) int {
	v := rows{R: map[string]map[string]int{}}
	m := v.R["a"]
	v.R["a"] = map[string]int{"k": n}
	return b2(m == nil, v.R["a"] == nil)
}
func C2(n int) int {
	v := rows{R: map[string]map[string]int{"a": {"k": n}}}
	m := v.R["a"]
	v.R["a"] = nil
	return b2(m == nil, v.R["a"] == nil)
}
func C3(n int) int {
	v := rows{R: map[string]map[string]int{"a": {"k": n}}}
	m := v.R["a"]
	delete(v.R, "a")
	return b2(m == nil, v.R["a"] == nil)
}
func C4(n int) int {
	v := rows{}
	m := v.R
	v.R = map[string]map[string]int{"a": {}}
	return b2(m == nil, v.R == nil)
}
func C5(n int) int {
	v := rows{R: map[string]map[string]int{"a": nil}}
	m, ok := v.R["a"]
	v.R = nil
	return b2(m == nil, ok)
}
func C6(n int) int {
	v := shop{}
	m := v.Stock
	v.Stock = map[string]int{"k": n}
	r := 0
	for range n & 3 {
		r = r*4 + b2(m == nil, v.Stock == nil)
		v.Stock = nil
	}
	return r
}
func C7(n int) int {
	v := full(n)
	r := 0
	for range n & 3 {
		m := v.Stock
		v.Stock = nil
		if m == nil {
			r++
		}
		r *= 2
	}
	return r
}
func C8(n int) int {
	v := shop{}
	m := v.Stock
	if n > 3 {
		v.Stock = map[string]int{"k": n}
	} else {
		n++
	}
	if n > 1 {
		n--
	}
	return b2(m == nil, v.Stock == nil)*10 + n
}
func C9(n int) int {
	v := shop{}
	m := v.Stock == nil
	v.Stock = map[string]int{"k": n}
	v.Stock["z"] = 1
	return b2(m, v.Stock == nil) + len(v.Stock)
}
func C10(n int) int {
	v := shop{}
	m := v.Stock
	v.set(n)
	v.Stock["z"] = 1
	return b2(m == nil, v.Stock == nil) + len(v.Stock)*5
}
func C11(n int) int {
	v := full(n)
	m := v.Stock
	v.Stock["z"] = 1
	return b2(m == nil, v.Stock == nil) + len(m)*5
}
func C12(n int) int {
	v := deep{}
	m := v.In.In.Stock
	v.In.In = full(n)
	return b2(m == nil, v.In.In.Stock == nil)
}
func C13(n int) int {
	v := shop{}
	m := v.Stock
	o := m
	v.Stock = map[string]int{"k": n}
	return b2(o == nil, m != nil)
}
func C14(n int) int {
	v := shop{}
	if m := v.Stock; m == nil {
		v.Stock = map[string]int{"k": n}
		if m == nil {
			return 1
		}
	}
	return 2
}
func C15(v shop, n int) int {
	m := v.Stock
	if m == nil {
		m = map[string]int{"d": n}
	}
	v.Stock = nil
	return b2(m == nil, v.Stock == nil) + len(m)*4
}
func C16(v *shop, n int) int {
	if v == nil {
		return 9
	}
	m := v.Stock
	if m == nil {
		v.Stock = map[string]int{}
	}
	return b2(m == nil, v.Stock == nil)
}
func (s *shop) swap(m map[string]int) map[string]int { old := s.Stock; s.Stock = m; return old }
func C17(n int) int                                  { v := full(n); m := v.swap(nil); return b2(m == nil, v.Stock == nil) }
func C18(n int) int {
	v := shop{}
	m := v.swap(map[string]int{"k": n})
	return b2(m == nil, v.Stock == nil)
}
func (s *shop) reset() bool { m := s.Stock; s.Stock = nil; return m != nil }
func C19(n int) int         { v := full(n); a := v.reset(); return b2(a, v.reset()) }
func (s *shop) ensure() bool {
	m := s.Stock
	if s.Stock == nil {
		s.Stock = map[string]int{}
	}
	return m == nil
}
func C20(n int) int { v := shop{}; a := v.ensure(); return b2(a, v.ensure()) }
func (s *shop) add(k string, n int) bool {
	m := s.Stock
	if m == nil {
		s.Stock = make(map[string]int)
	}
	s.Stock[k] += n
	return m == nil
}
func C21(n int) int { v := shop{}; a := v.add("a", n); return b2(a, v.add("a", 2)) + v.Stock["a"]*5 }
func C22(n int) int {
	var p *shop = &shop{}
	q := p
	m := p.Stock
	q.Stock = map[string]int{"k": n}
	return b2(m == nil, p.Stock == nil)
}
func C23(n int) int {
	type g struct{ a, b map[string]int }
	v := g{a: map[string]int{"k": n}}
	x, y := v.a, v.b
	v.a, v.b = y, x
	return b2(x == nil, v.a == nil)*4 + b2(y == nil, v.b == nil)
}
func C24(s string, n int) int {
	v := shop{}
	m := v.Stock
	for _, c := range s {
		if c == 'a' {
			v.Stock = map[string]int{"k": n}
		}
	}
	if m == nil && v.Stock != nil {
		return 1
	}
	return 0
}
func C25(n int) int {
	v := big{}
	m, l := v.Stock, v.Xs
	v = big{Stock: map[string]int{"k": n}, Xs: []int{1}}
	return b2(m == nil, l == nil)*4 + b2(v.Stock == nil, v.Xs == nil)
}
func C26(n int) int {
	v := shop{Stock: map[string]int{}}
	m := v.Stock
	v.Stock = nil
	w := shop{m}
	v.Stock = w.Stock
	return b2(m == nil, v.Stock == nil)
}
