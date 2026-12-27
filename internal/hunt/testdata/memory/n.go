package x

type P_n struct{ A, B int }
func (p *P_n) Inc() int { p.A++; return p.A }
type L_n struct{ Xs []int }
func (l *L_n) Set(x int) int { l.Xs[0] = x; return x }
func (l *L_n) Keep(x int) int { l.Xs = append(l.Xs[:0], x); return x }
func put_n(b []byte) int { b[0] = 7; return 1 }

// alias read
// pointer read
// byte array
func R8(a int) (int, int) { p := P_n{a, 0}; q := &p.A; x := *q; return x, p.Inc() }
func R9(a int) (int, int) { p := P_n{a, 0}; q := &p.A; p.Inc(); return *q, p.A }
func (p *P_n) Two() (int, int) { q := &p.A; return *q, p.Inc() }
