package x

type P_j struct{ A, B int }
type Opt_j struct { N *int; Q *P_j; K int; In P_j }

func or_j(p *int, d int) int { if p == nil { return d }; return *p }
func (p *P_j) Get() int { return p.A }
func (p *P_j) GetOr(d int) int { if p == nil { return d }; return p.A }
func (p *P_j) Inc() int { p.A++; return p.A }
func (o Opt_j) W(n int) Opt_j { o.N = &n; return o }
func (o Opt_j) K1() *int { return &o.K }
func (o *Opt_j) K2() *int { return &o.K }
func (o *Opt_j) In2() *P_j { return &o.In }

func J13(xs []int) int { var prev *int; n := 0; for i := range xs { if prev != nil { n += *prev * i }; prev = &xs[i] }; return n }
func J19(a, b int) int { ps := []P_j{{a, b}, {b, a}}; p := &ps[0]; ps[0], ps[1] = ps[1], ps[0]; return p.A }
func J22(a, b int) int { xs := []int{a, b}; p, q := &xs[0], &xs[a&1]; *p = 7; return *q }
func J23(a, b int) int { xs := []int{a, b}; p, q := &xs[0], &xs[a&1]; *p, *q = *q, *p; return xs[0]*10 + xs[1] }
func J29(a, b int) (n int) { ps := []P_j{{a, b}, {b, a}}; for i, p := range ps { ps[1].A = 7; ps[i].B += p.A; n = n*10 + p.B + ps[i].B }; return }
func J31(a, b int) (n int) { ps := make([]P_j, 3); ps[0].A = a; for i := 1; i < 3; i++ { ps[i] = ps[i-1]; ps[i-1].A++; ps[i].B += b }; return ps[2].A*100 + ps[2].B*10 + ps[1].A }
