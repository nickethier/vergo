package x

type P_l struct{ A, B int }
func (p *P_l) Inc() int  { p.A++; return p.A }
type L_l struct{ Xs []int; N int; In P_l; Bs []byte; Ps []P_l; Arr [3]uint8 }
func (l *L_l) Set(i, x int) int  { l.Xs[i] = x; return x }
func (l *L_l) SetB(i int, x byte) int  { l.Bs[i] = x; return int(x) }
func (l *L_l) SetP(i, x int) int  { l.Ps[i].A = x; return x }
func (l *L_l) Mark(i int) int  { l.Arr[i]++; return int(l.Arr[i]) }
func (l *L_l) Next() int         { l.N++; return l.N }
func (l *L_l) Self() *L_l         { l.N++; return l }
func (l *L_l) AddP(a, b int) int { l.N += a; return l.N * b }
func first_l(xs []int, n int) int { return xs[0] + n }
func fill_l(b []byte, x byte) int { for i := range b { b[i] = x + byte(i) }; return len(b) }
func sum_l(xs []int) (n int) { for _, x := range xs { n += x }; return }
func gen_l[T any](l *L_l, x T) (int, int) { return l.N, l.Next() }
func genX_l[T any](l *L_l, x T) (int, int) { xs := l.Xs; return xs[0], l.Set(0, 5) }
func apply_l(f func() int) int { return f() }

func M09(a byte) []byte { var b [4]byte; return append([]byte{byte(fill_l(b[:], a))}, b[1:3]...) }
func M14(a int) int { x := a; p := &x; f := func() int { x += 2; return 1 }; f(); return *p }
func M31(a int) int { l := L_l{Xs: []int{a, 1}}; xs := l.Xs; switch xs[0] { case l.Set(0, 5): return 1 }; return 2 }
func M35(a int) (n int) { l := L_l{Xs: []int{a, 1, 3}}; for i := range l.Xs { n = n*10 + l.Set(i, i) }; return n + l.Xs[0] }
func (l *L_l) Loop(a int) (n int) { for _, x := range l.Xs { n = n*10 + l.Set(2, a) + x }; return n + l.Xs[0] }
func (l *L_l) Loop2(a int) (n int) { for i, x := range l.Xs { l.Xs[2] = a; n = n*10 + x + l.Xs[i] }; return n }
func (l *L_l) Loop3(a int) (n int) { for _, x := range l.Xs { n = n*10 + x + l.Set(2, a) }; return n }
func (l *L_l) Rd() int { xs := l.Xs; l.Xs[0] = 4; return xs[0] }
func M40(a int) (n int) { l := L_l{Xs: []int{a, 1, 3}}; return l.Rd() }
func (l *L_l) Rd2() int { xs := l.Xs; l.Set(0, 4); return xs[0] }
func M41(a int) (n int) { l := L_l{Xs: []int{a, 1, 3}}; return l.Rd2() }
