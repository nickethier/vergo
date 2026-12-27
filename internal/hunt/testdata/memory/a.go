package x

type P_a struct{ A, B int }
type S_a struct {
	Xs []int
	N  int
}
type T_a struct {
	Arr [3]int
	In  P_a
	Ps  []P_a
}

func A02(a, b int) (int, int) { xs := []P_a{{a, b}, {1, 2}}; p := &xs[0]; xs[0].A = 5; p.B = 7; return p.A, xs[0].B }
func A17(a int) int { x := []int{a, 1, 2}; n := 0; for i, v := range x { x[2] = 10; n += v * (i + 1) }; return n }

type Stack_a[E any] struct{ items []E }

func (s *Stack_a[E]) Push(e E) { s.items = append(s.items, e) }
func (s *Stack_a[E]) Pop() (e E, ok bool) {
	if len(s.items) == 0 { return }
	e = s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return e, true
}
func (s Stack_a[E]) Peek() E { return s.items[len(s.items)-1] }
func (s *Stack_a[E]) Items() []E { return s.items }

func B04(xs []int) []int { var s Stack_a[int]; for _, x := range xs { if x%3 == 0 { s.Pop() } else { s.Push(x) } }; return s.items }
func B06(a, b int) (P_a, P_a) { var s Stack_a[P_a]; s.Push(P_a{a, b}); p := s.Peek(); s.items[0].A = 4; return p, s.Peek() }

type Set_a[K comparable] map[K]struct{}

func (s Set_a[K]) Add(k K)      { s[k] = struct{}{} }
func (s Set_a[K]) Has(k K) bool { _, ok := s[k]; return ok }
func B08(xs []int) int { m := map[int]int{}; k := m; for _, x := range xs { m[x]++ }; k[1] = 5; return m[1] + len(m) }
func bump_a(m map[int]int, k int) int { m[k]++; return m[k] }
func B11(a, b int) int { m := map[int]int{a: 1}; m[a], m[b] = m[b]+3, m[a]+10; return m[a]*100 + m[b] }
func inc_a(p *P_a) int { p.A++; return p.A }
func B22(a int) int { p := P_a{a, 1}; return inc_a(&p)*100 + inc_a(&p) }
func B25(a int) int { xs := []P_a{{a, 1}, {2, 3}}; for i := range xs { inc_a(&xs[i]) }; return xs[0].A*10 + xs[1].A }
func B26(a int) int { xs := []P_a{{a, 1}, {2, 3}}; for _, x := range xs { inc_a(&x) }; return xs[0].A*10 + xs[1].A }
