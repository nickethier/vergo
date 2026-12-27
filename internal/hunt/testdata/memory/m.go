package x

type P_m struct{ A, B int }
type L_m struct{ Xs []int; N int; In P_m; Bs []byte }
func (l *L_m) Set(i, x int) int  { l.Xs[i] = x; return x }
func (l *L_m) SetB(i int, x byte) int  { l.Bs[i] = x; return int(x) }
func (l *L_m) Next() int         { l.N++; return l.N }
type R_m struct{ Arr [3]uint8; N int }
func (l *R_m) Mark(i int) int  { l.Arr[i]++; return int(l.Arr[i]) }
func (l *R_m) All(x uint8) int  { l.Arr = [3]uint8{x, x, x}; return 1 }
func (l *R_m) Sum() (n int)  { for i := range l.Arr { n += int(l.Arr[i]); l.Arr[2]++ }; return }
func (l *R_m) SumC() (n int)  { for _, x := range l.Arr { n += int(x); l.Arr[2]++ }; return }

func N04(a int) (int, int) { l := R_m{N: a}; r := l.Arr; return int(r[1]), l.Mark(1) }
func (l *L_m) Loop(a int) (n int) { for _, x := range l.Xs { n = n*10 + l.Set(2, a) + x }; return n + l.Xs[0] }
func (l *L_m) Loop2(a int) (n int) { for i, x := range l.Xs { l.Xs[2] = a; n = n*10 + x + l.Xs[i] }; return n }
func (l *L_m) Loop3(a int) (n int) { for _, x := range l.Xs { if x > 0 { l.Next() }; l.Xs[2] += x; n = n*10 + l.N }; return n }
func (l *L_m) Loop4(a int) (n int) { xs := l.Xs; for i := range xs { l.Xs[2] = a; n = n*10 + xs[i] }; return n }
func N17(a int) (n int) { l := L_m{Xs: []int{a, 1, 3}}; return l.Loop4(a) }
func (l *L_m) Loop5(a int) (n int) { for i := range l.Xs { p := &l.Xs[i]; l.Xs[2] = a; n = n*10 + *p }; return n }
func N18(a int) (n int) { l := L_m{Xs: []int{a, 1, 3}}; return l.Loop5(a) }
func (l *L_m) Loop6(a int) (n int) { for _, x := range l.Xs { l.Xs = append(l.Xs, x+a); n += len(l.Xs) }; return n }
func (l *L_m) Loop7(a int) (n int) { for _, x := range l.Xs { l.Xs = l.Xs[:len(l.Xs)-1]; n = n*10 + x + len(l.Xs) }; return n }
func N20(a int) (n int) { l := L_m{Xs: []int{a, 1, 3}}; n = l.Loop7(a); return n*10 + len(l.Xs) }
func (l *L_m) Loop8(a int) (n int) { for i, x := range l.Xs { l.Xs[0], l.Xs[i] = x, l.Xs[0]; n = n*10 + x }; return n }
func N21(a int) (n int) { l := L_m{Xs: []int{a, 1, 3}}; n = l.Loop8(a); return n*10 + l.Xs[0] }
func (l *L_m) Same(xs []int) int { l.Xs[0] = 9; return xs[0] }
func (l *L_m) Take(xs []int) { l.Xs = xs }
func (l *L_m) Give() []int { xs := l.Xs; l.Xs = nil; return xs }
func N28(a int) int { l := L_m{Xs: []int{a, 1, 3}}; m := L_m{Xs: l.Give()}; m.Set(0, 4); l.Xs = append(l.Xs, 5); return m.Xs[0]*10 + l.Xs[0] }
func (l *L_m) Swap(m L_m) L_m { l.Xs, m.Xs = m.Xs, l.Xs; return m }
func N29(a int) int { l := L_m{Xs: []int{a, 1, 3}}; m := l.Swap(L_m{Xs: []int{4}}); m.Set(0, 8); return l.Xs[0]*10 + m.Xs[0] }
