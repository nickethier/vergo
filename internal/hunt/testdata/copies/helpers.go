package copies

// A helper changes the list of a struct, and the caller has a second name for it.

func put(xs []int, x int) { xs[0] = x }
func swap(xs []int) {
	if len(xs) > 1 {
		xs[0], xs[1] = xs[1], xs[0]
	}
}
func (b *box) put(x int)        { put(b.Xs, x) }
func (b *box) put2(x int)       { b.put(x); b.N++ }
func (b *box) swap() int        { swap(b.Xs); return b.N }
func (b *box) set(xs []int)     { b.Xs = xs }
func holding(xs []int) *box     { return &box{Xs: xs} }
func puts(b *box, x int) int    { fill(b.Xs, x); return b.N }
func putter(b *box, x int) *box { put(b.Xs, x); return b }

func H1(x, y int) int  { p := mk(x); q := *p; fill(p.Xs, y); return q.Xs[0] }
func H2(x, y int) int  { p := mk(x); q := *p; put(p.Xs, y); return q.Xs[0] }
func H3(x, y int) int  { p := mk(x); q := *p; p.put(y); return q.Xs[0] }
func H4(x, y int) int  { p := mk(x); q := p; put(p.Xs, y); return q.Xs[0] }
func H5(x, y int) int  { p := mk(x); q := *p; put(q.Xs, y); return p.Xs[0] }
func H6(x, y int) int  { p := mk(x); q := p.copied(); put(p.Xs, y); return q.Xs[0] }
func H7(x, y int) int  { p := mk(x); o := outer{B: *p}; put(p.Xs, y); return o.B.Xs[0] }
func H8(x, y int) int  { p := mk(x); q := &box{Xs: p.Xs}; q.put(y); return p.Xs[0] }
func H9(x, y int) int  { p := mk(x); xs := p.Xs; p.put2(y); return xs[0] + p.N }
func H10(x int) int    { ys := []int{x, 1}; b := &box{Xs: ys}; n := b.swap(); return ys[0] + n }
func H11(x int) int    { ys := []int{x, 1}; b := &box{}; b.set(ys); b.swap(); return ys[0] }
func H12(x int) int    { ys := []int{x, 1}; b := holding(ys); b.swap(); return ys[0] }
func H13(x, y int) int { ys := []int{x, 1}; b := box{Xs: ys}; n := puts(&b, y); return ys[1] + n }
func H14(x, y int) int { ys := []int{x, 1}; b := putter(&box{Xs: ys}, y); return ys[0] + b.N }
func H15(x, y int) int { ys := []int{x, 1}; o := &outer{B: box{Xs: ys}}; o.B.put(y); return ys[0] }
func H16(x, y int) int { ys := []int{x, 1}; bs := []box{{Xs: ys}}; bs[0].put(y); return ys[0] }
func H17(ys []int, y int) int {
	if len(ys) == 0 {
		return 0
	}
	b := holding(ys)
	if y > 2 {
		b.put(y)
	}
	return ys[0]
}
func H18(x, y int) int { b := mk(x); b.put(y); return b.Xs[0] + b.swap() }
func H19(x, y int) int {
	b := mk(x)
	c := mk(y)
	c.swap()
	b.Xs, c.Xs = c.Xs, b.Xs
	return b.Xs[0]*3 + c.Xs[0]
}
