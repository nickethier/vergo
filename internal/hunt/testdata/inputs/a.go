// Package inputs changes structs behind pointers that a function gets or makes.
package inputs

type Q struct {
	Runs []int
	N    int
	Tag  string
	R    R
}

type R struct {
	K  int
	Xs []int
}

type P struct {
	N    int
	Next *P
	Num  *int
}

func (q *Q) Prune(now int) {
	var kept []int
	for _, t := range q.Runs {
		if t > now {
			kept = append(kept, t)
		}
	}
	q.Runs = kept
}

func (q *Q) Clear()   { q.Runs = nil }
func (q *Q) Up(n int) { q.N += n }
func (q *Q) Many(n int) {
	for range n & 3 {
		q.N++
		q.Runs = append(q.Runs, q.N)
	}
}

func (q *Q) Self() *Q { return q }

type B struct {
	Runs []int
	Box  [3]int8
}

func (b B) Sum() int { return len(b.Runs) + int(b.Box[0]) + int(b.Box[2])*3 }

func (q *B) Swap(i int) { q.Box[i&1], q.Box[2] = q.Box[2], q.Box[i&1] }
func (r *R) Fill(n int) {
	r.Xs = nil
	for i := range n & 3 {
		r.Xs = append(r.Xs, i*r.K)
	}
}
func add(q *Q, n int) int { q.N += n; q.Clear(); return q.N }
func both(q *Q, r *R)     { q.N++; r.K += q.N; q.Runs = r.Xs }
func (q Q) Sum() int {
	return total(q.Runs, q.N) + len(q.Tag) + q.R.K
}

func total(xs []int, s int) int {
	for _, r := range xs {
		s = s*3 + r
	}
	return s
}

func A1(q *Q, n int) int {
	if q == nil {
		return -1
	}
	q.Prune(n)
	return q.Sum()
}
func A2(q *Q, n int) int { q.Prune(n); return q.Sum() }
func A3(q *Q, n int) int {
	if q == nil || n < 0 {
		return -1
	}
	q.Many(n)
	q.Prune(2)
	return q.Sum()
}
func A4(q *Q, n int) int {
	if q == nil || q.N == n {
		return -1
	}
	q.Many(n)
	return q.Sum()
}
func A5(q *Q, n int) int {
	if n > 0 {
		q.Many(n)
		return q.N
	}
	return n
}
func A6(q *Q, n int) int {
	if q != nil {
		q.Many(n)
		return q.N
	}
	return n
}
func A7(q, r *Q, n int) int {
	if q == nil || r == nil {
		return -1
	}
	q.Many(n)
	r.Up(3)
	return q.Sum()*7 + r.Sum()
}
func A8(q *Q, r *R, n int) int {
	if q == nil || r == nil {
		return -1
	}
	r.Fill(n)
	q.Many(n)
	return q.Sum()*7 + r.K
}
func A9(q *Q, p *int, n int) int {
	if q == nil || p == nil {
		return -1
	}
	q.Many(n)
	*p = 4
	return q.Sum()*7 + *p
}
func A10(p *P, n int) int {
	if p == nil {
		return -1
	}
	p.N = n
	if p.Next != nil {
		return p.Next.N
	}
	return p.N
}
func A11(p *P, n int) int {
	if p == nil || p.Num == nil {
		return -1
	}
	p.N = n
	return *p.Num + p.N
}
func A13(q *Q, n int) int {
	if q == nil {
		return -1
	}
	old := *q
	q.Many(n)
	return old.Sum()*7 + q.Sum()
}
func A14(q *Q, n int) int {
	if q == nil {
		return -1
	}
	r := q
	r.Many(n)
	return q.Sum()
}
func A15(q *Q, n int) int {
	if q == nil {
		return -1
	}
	r := q.Self()
	r.Many(n)
	return q.Sum()
}
func A16(q *Q, n int) int {
	if q == nil {
		return -1
	}
	f := func() { q.Many(n) }
	f()
	return q.Sum()
}
func A17(q *Q, n int) int {
	if q == nil {
		return -1
	}
	q.R.Fill(n)
	return q.Sum() + len(q.R.Xs)
}
func A18(q *B, n int) int {
	if q == nil {
		return -1
	}
	q.Swap(n)
	return q.Sum()
}
func A19(q *Q, qs []Q, n int) int {
	if q == nil || len(qs) == 0 {
		return -1
	}
	q.Many(n)
	return q.Sum()*7 + qs[0].N
}
func A20(q *B, xs []int, n int) int {
	if q == nil || len(xs) == 0 {
		return -1
	}
	q.Box[0] = int8(n)
	q.Runs = nil
	return q.Sum()*7 + xs[0]
}
func A21(q *Q, n int) int {
	if q == nil {
		return -1
	}
	add(q, n)
	return q.Sum() + add(q, 2)
}
func A22(n int) int { q := &Q{N: n}; q.Many(n); q.Prune(2); return q.Sum() }
func A23(n int) int { q := &Q{N: n}; r := q; r.Many(n); return q.Sum() }
func A24(n int) int { q := &Q{N: n}; r := &q.R; r.Fill(n); return q.Sum() + len(q.R.Xs) }
func A25(n int) int { q, r := &Q{N: n}, &R{K: n}; both(q, r); q.Many(n); return q.Sum()*7 + r.K }
func A26(n int) int {
	t := 0
	for i := range n & 3 {
		q := &Q{N: i}
		q.Many(n)
		q.Prune(1)
		t = t*5 + q.Sum()
	}
	return t
}
func A27(n int) int {
	var l []*Q
	for i := range n & 3 {
		q := &Q{N: i}
		l = append(l, q)
		q.Many(n)
	}
	t := 0
	for _, q := range l {
		t = t*5 + q.Sum()
	}
	return t
}
func A28(q *Q, n int) int {
	if q == nil {
		return -1
	}
	if n > 2 {
		q = &Q{N: 9}
	}
	q.Many(n)
	return q.Sum()
}
func A29(q *Q, n int) int {
	if q == nil {
		return -1
	}
	q.Many(n)
	*q = Q{N: 3}
	q.Up(1)
	return q.Sum()
}
func A30(q *Q, n int) int {
	q.Up(1)
	if q == nil {
		return -1
	}
	q.Many(n)
	return q.Sum()
}
func A31(q *Q, n int) int {
	if q == nil {
		n = 3
	}
	q.Many(n)
	return q.Sum()
}
func A32(q *Q, n int) int {
	if q == nil {
		return -1
	}
	for i := range q.Runs {
		q.Up(i)
	}
	q.Prune(n)
	return q.Sum()
}
func A33(q *Q, n int) int {
	if q == nil {
		return -1
	}
	for len(q.Runs) > 0 && n > 0 {
		q.Runs = q.Runs[1:]
		n--
	}
	return q.Sum()
}
func A34(q *Q, n int) int {
	if q == nil {
		return -1
	}
	defer q.Clear()
	q.Many(n)
	return q.Sum()
}
func A35(q *Q, n int) int {
	if q == nil {
		return -1
	}
	x := q.N + add(q, n)
	return x
}
func A36(q *Q, n int) int {
	if q == nil {
		return -1
	}
	xs := q.Runs
	q.Prune(n)
	return q.Sum()*7 + len(xs)
}
func A37(q *Q, n int) int {
	if q == nil || len(q.Runs) == 0 {
		return -1
	}
	xs := q.Runs
	q.Runs[0] = n
	q.Up(1)
	return q.Sum()*7 + xs[0]
}
func A38(q *Q, v any, n int) int {
	if q == nil {
		return -1
	}
	q.Many(n)
	if r, ok := v.(int); ok {
		return r + q.N
	}
	return q.Sum()
}
func A39(q *Q, n int) (t int) {
	if q == nil {
		return -1
	}
	for i := range 3 {
		if i == n {
			continue
		}
		q.Up(i)
		t += q.Sum()
	}
	q.Prune(1)
	return t + q.Sum()
}
func A40(q *Q, n int) int {
	if n == 7 {
		return 0
	}
	if q == nil {
		return -1
	}
	q.Prune(n)
	return q.Sum()
}
func A41(q *Q, n int) int { n++; q.Clear(); q.Many(n); return q.Sum() }
func A42(q *Q, f func(int) int, n int) int {
	if q == nil || f == nil {
		return -1
	}
	q.Prune(f(n))
	return q.Sum()
}

type S struct {
	Runs []int
	Box  [3]int
}

func A43(s *S, n int) int { s.Runs = append(s.Runs, n); return len(s.Runs) + s.Box[0] }
