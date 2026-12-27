package x

type P_i struct{ A, B int }
type Opt_i struct {
	N *int
	Q *P_i
	S *string
	K int
	Xs []int
}

func or_i(p *int, d int) int { if p == nil { return d }; return *p }
func of_i(n int) *int { return &n }
func ofT_i[T any](n T) *T { return &n }
func orT_i[T any](p *T, d T) T { if p != nil { return *p }; return d }
func find_i(ps []P_i, a int) *P_i { for i := range ps { if ps[i].A == a { return &ps[i] } }; return nil }
func findv_i(ps []P_i, a int) *P_i { for _, p := range ps { if p.A == a { return &p } }; return nil }
func last_i(ps []P_i) *P_i { var r *P_i; for i := range ps { r = &ps[i] }; return r }

func I06(ps []P_i, a int) int { if p := findv_i(ps, a); p != nil { return p.B }; return -1 }
func I13(a, b int) int { o := Opt_i{Q: &P_i{a, b}}; r := o; r.Q = &P_i{b, a}; return o.Q.A*10 + r.Q.A }
func I18(a, b int) int { x, y := a, b; p := &x; if a > b { p = &y }; return *p }
func I19(a, b int) int { x, y := a, b; p, q := &x, &y; p, q = q, p; return *p*10 + *q }
func I21(xs []int) int { var best *int; for _, x := range xs { if best == nil || x > *best { best = &x } }; return or_i(best, -1) }
func I23(xs []int) int { ps := []*int{}; for _, x := range xs { ps = append(ps, &x) }; n := 0; for _, p := range ps { n = n*3 + *p }; return n }
func clone_i(o *Opt_i) *Opt_i { if o == nil { return nil }; c := *o; return &c }
func merge_i(a, b Opt_i) Opt_i { if b.N != nil { a.N = b.N }; if b.K != 0 { a.K = b.K }; return a }
func I28(a, b int) int { x := merge_i(Opt_i{K: a}, Opt_i{N: &b}); y := merge_i(x, Opt_i{K: b}); return x.K*100 + y.K*10 + *y.N }
func chain_i(o *Opt_i) int { return o.Q.B + *o.N }
