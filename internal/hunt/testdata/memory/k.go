package x


type P_k struct{ A, B int }
func (p *P_k) Inc()  { p.A++ }
func (p *P_k) Add(q P_k) int { p.A += q.A; p.B += q.B; return p.A }
type Stack_k[E any] struct{ items []E; n int }
func (s *Stack_k[E]) Push(e E)     { s.items = append(s.items, e); s.n++ }
func (s *Stack_k[E]) Pop() (e E, ok bool) { if len(s.items) == 0 { return }; e = s.items[len(s.items)-1]; s.items = s.items[:len(s.items)-1]; return e, true }
func (s *Stack_k[E]) Peek() (e E)  { if len(s.items) == 0 { return }; return s.items[len(s.items)-1] }
func (s *Stack_k[E]) Len() int     { return len(s.items) }
func (s *Stack_k[E]) Clone() Stack_k[E] { return Stack_k[E]{items: append([]E(nil), s.items...), n: s.n} }
func (s *Stack_k[E]) Shallow() Stack_k[E] { return *s }
func NewStack_k[E any](xs ...E) *Stack_k[E] { return &Stack_k[E]{items: xs} }

type Queue_k struct{ in, out Stack_k[int] }
func (q *Queue_k) Push(x int) { q.in.Push(x) }
func (q *Queue_k) Pop() (int, bool) { if q.out.Len() == 0 { for q.in.Len() > 0 { x, _ := q.in.Pop(); q.out.Push(x) } }; return q.out.Pop() }

type Ring_k struct{ buf []int; r, w, n int }
func NewRing_k(n int) *Ring_k { return &Ring_k{buf: make([]int, n)} }
func (r *Ring_k) Put(x int) bool { if r.n == len(r.buf) { return false }; r.buf[r.w] = x; r.w = (r.w + 1) % len(r.buf); r.n++; return true }
func (r *Ring_k) Get() (x int, ok bool) { if r.n == 0 { return }; x = r.buf[r.r]; r.r = (r.r + 1) % len(r.buf); r.n--; return x, true }

type Heap_k struct{ xs []int }
func (h *Heap_k) Push(x int) { h.xs = append(h.xs, x); i := len(h.xs) - 1; for i > 0 { p := (i - 1) / 2; if h.xs[p] <= h.xs[i] { break }; h.xs[p], h.xs[i] = h.xs[i], h.xs[p]; i = p } }

func K03(xs []int) int { var s Stack_k[int]; for _, x := range xs { s.Push(x) }; c := s.Shallow(); s.Pop(); return s.Peek()*10 + c.Len() + c.Peek() }
func K08(xs []int) (n int) { q := Queue_k{}; for i, x := range xs { q.Push(x); if i%2 == 1 { y, _ := q.Pop(); n = n*3 + y } }; return }
func K09(xs []int) (n int) { r := NewRing_k(2); for i, x := range xs { r.Put(x); if i%3 == 2 { y, _ := r.Get(); n = n*3 + y } }; return n*10 + r.n }
func K10(xs []int) []int { var h Heap_k; for _, x := range xs { h.Push(x) }; return h.xs }
func Map_k[T, U any](xs []T, f func(T) U) []U { out := make([]U, 0, len(xs)); for _, x := range xs { out = append(out, f(x)) }; return out }
func Filter_k[T any](xs []T, f func(T) bool) []T { out := xs[:0]; for _, x := range xs { if f(x) { out = append(out, x) } }; return out }
func FilterC_k[T any](xs []T, f func(T) bool) (out []T) { for _, x := range xs { if f(x) { out = append(out, x) } }; return out }
func K18(xs []int) []P_k { n := 0; return Map_k(xs, func(x int) P_k { n += x; return P_k{x, n} }) }
func rev_k(xs []int) []int { ys := make([]int, len(xs)); for i, x := range xs { ys[len(xs)-1-i] = x }; return ys }
func K24(xs []int, i int) []int { return append(xs[:i], xs[i+1:]...) }
func K27(a P_k, bs []P_k) (P_k, P_k) { t := a; u := a; for i, b := range bs { if i%2 == 0 { t.Add(b); u = t } else { u.Add(t); u, t = t, u } }; return t, u }
func K29(bs []P_k) (r []P_k) { ps := make([]P_k, 2); for i, b := range bs { ps[i%2].Add(b); ps[(i+1)%2].Add(ps[i%2]) }; return ps }
func K30(bs []P_k) (n int) { ps := make([]P_k, 2); for i, b := range bs { q := ps[i%2]; ps[i%2].Add(b); ps[(i+1)%2].Add(q); n = n*3 + ps[0].A }; return }
func K31(bs []P_k) (n int) { ps := append([]P_k(nil), bs...); for i := range ps { p := ps[i]; p.Inc(); ps[i].Add(p); n += ps[i].A }; return }
