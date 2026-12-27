package x

type P_c struct{ A, B int }

func (p *P_c) Inc() int      { p.A++; return p.A }
func (p *P_c) Set(a, b int)  { p.A, p.B = a, b }
func (p P_c) Sum() int       { return p.A*10 + p.B }
func (p *P_c) Swap()         { p.A, p.B = p.B, p.A }
func (p *P_c) Copy(q P_c)      { *p = q }

type Buf_c struct {
	Xs  []int
	N   int
	In  P_c
	Arr [3]uint8
}

func (b *Buf_c) Push(x int)     { b.Xs = append(b.Xs, x); b.N++ }
func (b *Buf_c) Reset()         { b.Xs = b.Xs[:0]; b.N = 0 }
func (b *Buf_c) Set(i, x int)   { b.Xs[i] = x }
func (b *Buf_c) Get(i int) int  { return b.Xs[i] }
func (b *Buf_c) First() int     { if len(b.Xs) == 0 { return -1 }; return b.Xs[0] }
func (b *Buf_c) Slice() []int   { return b.Xs }
func (b *Buf_c) Mark(i int)     { b.Arr[i]++ }
func (b *Buf_c) Bump() int      { return b.In.Inc() }

func C26(i int) int { b := Buf_c{Arr: [3]uint8{1, 2, 3}}; n := 0; for j := range b.Arr { b.Mark(2); n += int(b.Arr[j]) * (j + 1) }; return n }



func fill_c(b []byte, x byte) int { for i := range b { b[i] = x + byte(i) }; return len(b) }
func set0_c(b []byte, x byte) byte { old := b[0]; b[0] = x; return old }
func D02(x byte) (byte, int) { var a [4]byte; p := &a[1]; n := fill_c(a[:], x); return *p, n }
func D05(x byte) string { var a [4]byte; a[set0_c(a[:], 2)] = x; return string(a[:]) }
func D06(x byte) string { var a [4]byte; a[0] = set0_c(a[1:], x) + set0_c(a[1:], 5); return string(a[:]) }
func D10(n int) string { var a [8]byte; i := len(a); for n > 0 { i--; a[i] = byte('0' + n%10); n /= 10; if i == 0 { break } }; return string(a[i:]) }
