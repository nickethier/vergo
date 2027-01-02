package innermaps

// M goes into a struct, or the struct has a second name, while the code changes
// one of the inner maps.
type M = map[int]map[int]int

type S struct {
	M M
	N int
}

func (t *S) set(n int) { t.M[1][n] = 1 }
func (t *S) get() int  { return len(t.M[1]) }

func full(n int) S { a := map[int]int{}; t := S{M: M{1: a}}; a[n] = 1; return t }

func S1(n int) int { m := M{1: {}}; r := m[1]; t := S{M: m}; r[n] = 1; return len(t.M[1]) }
func S2(n int) int { m := M{1: {}}; r := m[1]; t := S{M: m}; t.M[1][n] = 1; return len(r) }
func S3(n int) int { t := S{}; a := map[int]int{}; t.M = M{1: a}; a[n] = 1; return len(t.M[1]) }
func S4(n int) int { m := M{1: {1: n}}; r := m[1]; t := S{M: m}; clear(r); return len(t.M[1]) }
func S5(n int) int {
	a := map[int]int{}
	m := M{}
	if n > 2 {
		m[1] = a
	}
	t := S{M: m}
	a[n] = 1
	return len(t.M[1])
}
func S6(n int) int {
	t := S{}
	for i := range n & 3 {
		a := map[int]int{}
		t.M = M{1: a}
		a[i] = 1
	}
	return len(t.M[1])
}
func S7(n int) int { t := full(n); return len(t.M[1]) }
func S8(n int) int {
	a := map[int]int{}
	t := S{M: M{1: a}}
	u := t
	a[n] = 1
	return len(t.M[1])*10 + len(u.M[1])
}
func S9(n int) int { m := M{1: {}}; m[1][n] = 2; t := S{M: m}; t.M[1][n]++; return t.M[1][n] }
func P1(n int) int { a := S{M: M{1: {}}}; ps := []*S{&a}; a.M[1][n] = 1; return len(ps[0].M[1]) }
func P2(n int) int {
	a, b := S{M: M{1: {}}}, S{M: M{1: {}}}
	p := &a
	if n > 2 {
		p = &b
	}
	a.M[2] = map[int]int{}
	return len(p.M)
}
func P3(c bool) int {
	a := S{M: M{1: {}}}
	var p *S
	if c {
		p = &a
	}
	a.M[1][5] = 1
	if p == nil {
		return 9
	}
	return len(p.M[1])
}
func P4(c bool) int {
	a := S{M: M{1: {1: 1}}}
	var p *S
	if c {
		p = &a
	}
	clear(a.M[1])
	if p == nil {
		return 9
	}
	return len(p.M[1])
}
func P5(c bool) int {
	a := S{M: M{1: {}}}
	var p *S
	if c {
		p = &a
	}
	a.set(5)
	if p == nil {
		return 9
	}
	return p.get()
}
func P6(c bool) int {
	a := &S{M: M{1: {1: 1}}}
	var p *S
	if c {
		p = a
	}
	delete(a.M[1], 1)
	if p == nil {
		return 9
	}
	return p.get()
}
func P7(n int) int { a := S{M: M{1: {}}}; p := &a; a.set(n); p.set(n + 1); return p.get()*10 + a.get() }
