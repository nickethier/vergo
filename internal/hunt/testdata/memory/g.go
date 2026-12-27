package x

import "slices"

type P_g struct{ A, B int }

func (p *P_g) Inc_g() int  { p.A++; return p.A }
func (p P_g) Sum() int   { return p.A*10 + p.B }

type Inc_g interface{ Inc_g() int }

type L_g struct{ Xs []int; N int; In P_g }

func (l *L_g) Set(i, x int) int  { l.Xs[i] = x; return x }
func (l *L_g) Push(x int) int    { l.Xs = append(l.Xs, x); l.N++; return len(l.Xs) }
func (l *L_g) Trunc(x int) int   { l.Xs = append(l.Xs[:0], x); return x }
func (l *L_g) Items() []int      { return l.Xs }
func (l *L_g) Next() int         { l.N++; return l.N }
func (l *L_g) Sort() int         { slices.Sort(l.Xs); return l.Xs[0] }
func first_g(xs []int) int       { return xs[0] }
func ident_g(xs []int) []int     { return xs }

func G04(a int) (int, int) { l := L_g{Xs: []int{a, 1}}; xs := l.Xs; return first_g(xs), l.Set(0, 5) }
func G05(a int) (int, int) { l := L_g{Xs: []int{a, 1}}; xs := l.Xs; return first_g(xs), l.Trunc(5) }
func G17(a int) []int { l := L_g{Xs: []int{a, 1}}; ys := []int{0, 0, 0}; ys[l.Next()] = l.Next(); return ys }
func mk_g(a int) *L_g { return &L_g{Xs: []int{a, 1}} }
func use_g(l *L_g, xs []int) (int, int) { return xs[0], l.Set(0, 5) }
func (l *L_g) Both(a int) (int, int) { xs := l.Xs; return xs[0], l.Set(0, 5) }
func incn_g(n *int) int { *n++; return *n }
type Num_g int
func (n *Num_g) Inc_g() int { *n++; return int(*n) }
