// Package pointers keeps pointers to elements of lists in variables and calls
// methods on them, also when something may replace the list.
package pointers

type Acc struct {
	Bal  int
	Log  []int
	Open bool
}

func (a *Acc) Take(n int) bool {
	if n > 100 {
		return false
	}
	a.Bal -= n
	a.Log = append(a.Log, n)
	return true
}
func (a *Acc) Get() int   { return a.Bal*3 + len(a.Log) }
func (a Acc) Val() int    { return a.Bal + 1 }
func (a *Acc) Reset()     { *a = Acc{Open: true} }
func touch(a *Acc, n int) { a.Bal += n; a.Open = !a.Open }

type In struct{ X []Acc }
type Bank struct {
	As    []Acc
	N     int
	Inner In
}

func (b *Bank) grow() { b.As = append(b.As, Acc{Bal: b.N}) }
func (b *Bank) find(x int) int {
	for i := range b.As {
		if b.As[i].Bal == x {
			return i
		}
	}
	return -1
}
func (b *Bank) count() { b.N++ }
func mk(x, y int) Bank { return Bank{As: []Acc{{Bal: x}, {Bal: y, Log: []int{1}}, {}}} }
func show(b Bank) int {
	n := b.N + len(b.As)
	for _, a := range b.As {
		n = n*7 + a.Bal + len(a.Log)*2
		for _, l := range a.Log {
			n = n*3 + l
		}
		if a.Open {
			n++
		}
	}
	return n
}

func A1(x, y, i int) int { b := mk(x, y); a := &b.As[i&1]; a.Take(y); a.Take(x); return show(b) }
func A2(x, y, i int) int { // the index changes
	b := mk(x, y)
	i &= 1
	a := &b.As[i]
	i++
	a.Take(y)
	b.As[i].Bal = 9
	a.Bal++
	return show(b)
}
func A3(x, y, i int) int { // the slice is replaced
	b := mk(x, y)
	a := &b.As[1]
	b.As = []Acc{{}, {}}
	a.Take(y)
	return show(b) + a.Bal
}
func A4(x, y, i int) int { // by a call
	b := mk(x, y)
	a := &b.As[1]
	b.grow()
	a.Take(y)
	return show(b) + a.Bal
}
func A5(x, y, i int) int { // out of range
	b := mk(x, y)
	a := &b.As[i]
	if x > 0 {
		a.Take(y)
	}
	return show(b)
}
func A6(x, y, i int) int {
	b := mk(x, y)
	if a := &b.As[i&1]; a.Take(y) {
		b.N++
		a.Bal = a.Bal * 2
	} else {
		a.Reset()
	}
	return show(b)
}
func A7(xs []int) int {
	b := mk(1, 2)
	for i, x := range xs {
		a := &b.As[i%3]
		if !a.Take(x) {
			continue
		}
		touch(a, x)
		b.N += a.Get()
	}
	return show(b)
}
func A8(x, y int) int {
	b := mk(x, y)
	for i := range b.As {
		a := &b.As[i]
		a.Take(x)
		if a.Bal == y {
			b.As[0].Bal = 5
			a.Take(1)
			break
		}
	}
	return show(b)
}
func (b *Bank) Pay(from, to, n int) bool {
	a := &b.As[from]
	c := &b.As[to]
	if !a.Take(n) {
		return false
	}
	c.Take(-n)
	b.N++
	return true
}
func A9(x, y, i int) int {
	b := mk(x, y)
	ok := b.Pay(i&1, 1, x)
	if ok {
		b.N += 5
	}
	return show(b)
}
func A10(x, y int) int { // the whole struct
	b := mk(x, y)
	a := &b.As[1]
	b = mk(y, x)
	a.Take(1)
	return show(b)
}
func A11(x, y int) int { // two names
	b := mk(x, y)
	p := &b
	a := &b.As[1]
	p.As = nil
	a.Take(1)
	return show(b)
}
func A12(x, y int) int { // an element is replaced
	b := mk(x, y)
	a := &b.As[1]
	b.As[1] = Acc{Bal: 77}
	a.Take(1)
	return show(b)
}
func A13(x, y int) int { // the order of the arguments
	b := mk(x, y)
	a := &b.As[1]
	return a.Get() + a.Val()*3 + b.As[1].Bal
}
func A14(x, y int) int { b := mk(x, y); a := &b.As[1]; return a.Bal + bump(a) }
func bump(a *Acc) int  { a.Bal++; return a.Bal }
func A15(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	n := bump(a)
	m := bump(a)
	return n*m + show(b)
}
func A16(x, y int) int { // local slice
	as := []Acc{{Bal: x}, {Bal: y}}
	a := &as[x&1]
	a.Take(3)
	as = append(as, *a)
	return show(Bank{As: as})
}
func A17(x, y int) int {
	as := []Acc{{Bal: x}, {Bal: y}}
	a := &as[x&1]
	as = append(as, *a)
	a.Take(3)
	return show(Bank{As: as})
}
func A18(x, y int) int { // moved in the list
	b := mk(x, y)
	a := &b.As[0]
	b.As[0], b.As[1] = b.As[1], b.As[0]
	a.Take(2)
	return show(b)
}
func A19(x, y int) int { // a shorter list
	b := mk(x, y)
	a := &b.As[2]
	b.As = b.As[:1]
	a.Take(2)
	return show(b) + a.Bal
}
func A20(x, y int) int {
	b := mk(x, y)
	b.Inner.X = []Acc{{Bal: 4}}
	a := &b.Inner.X[0]
	b.As = nil
	a.Take(x)
	return show(b) + b.Inner.X[0].Bal
}
func A21(x, y int) int {
	b := mk(x, y)
	b.Inner.X = []Acc{{Bal: 4}}
	a := &b.Inner.X[0]
	b.Inner = In{b.As}
	a.Take(x)
	return show(b) + a.Bal
}
func A22(x, y int) int { b := mk(x, y); a := &b.As[1]; b.count(); a.Take(x); return show(b) }
func A23(x, y int) int { b := mk(x, y); a := &b.As[1]; n := b.find(y); a.Take(n); return show(b) }
func A24(x, y int) int { b := mk(x, y); i := b.find(y); a := &b.As[i]; a.Take(x); return show(b) }
func A25(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	f := func() { b.As = nil }
	f()
	a.Take(x)
	return show(b)
}
func A26(x, y int) int { b := mk(x, y); a := &b.As[1]; defer a.Take(x); return show(b) }
func A27(x, y int) (n int) {
	b := mk(x, y)
	a := &b.As[1]
	c := a
	c.Take(x)
	a.Take(y)
	return show(b)
}
func A28(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	if a == nil {
		return 1
	}
	old := *a
	a.Take(x)
	return show(b) + old.Bal
}
func A29(x, y int) int { b := mk(x, y); as := b.As; a := &as[1]; a.Take(x); return show(b) }
func A30(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	b.As, b.N = b.As[1:], 2
	a.Take(x)
	return show(b)
}
func A31(as []Acc, i int) int {
	b := Bank{As: append([]Acc(nil), as...)}
	a := &b.As[i]
	a.Take(3)
	return show(b)
}
func A32(as []Acc, i int) int { a := &as[i]; a.Take(3); return a.Bal }
func A33(x int, xs []int) int {
	b := mk(x, 0)
	for _, v := range xs {
		i := b.find(v)
		if i < 0 {
			b.As = append(b.As, Acc{Bal: v})
			i = len(b.As) - 1
		}
		a := &b.As[i]
		touch(a, 1)
		a.Log = append(a.Log, v)
	}
	return show(b)
}
func (b *Bank) deep() { b.count(); b.deep2(2) }
func (b *Bank) deep2(n int) {
	if n > 0 {
		b.deep2(n - 1)
	} else {
		b.As = append(b.As, Acc{})
	}
}
func (b *Bank) refund(n int) { b.As[1].Bal += n; b.N-- }
func (b *Bank) drop()        { drop(b) }
func drop(c *Bank)           { c.As = c.As[:1] }
func (b *Bank) copied() int  { c := *b; c.As = nil; return len(c.As) + len(b.As) }
func A34(x, y int) int       { b := mk(x, y); a := &b.As[1]; b.deep(); a.Take(x); return show(b) + a.Bal }
func A35(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	b.refund(x)
	a.Take(x)
	b.refund(y)
	return show(b) + a.Bal
}
func A36(x, y int) int { b := mk(x, y); a := &b.As[1]; b.drop(); a.Take(x); return show(b) + a.Bal }
func A37(x, y int) int {
	b := mk(x, y)
	a := &b.As[1]
	n := b.copied()
	a.Take(x)
	return show(b) + a.Bal + n
}
func (b *Bank) Move(i, n int) bool {
	a := &b.As[i]
	b.count()
	if a.Get() < n || !a.Take(n) {
		b.count()
		return false
	}
	if j := b.find(n); j >= 0 {
		c := &b.As[j]
		c.Take(-n)
	}
	return a.Open
}
func A38(x, y, i int) int {
	b := mk(x, y)
	if b.Move(i&1, y) {
		return 1
	}
	b.Move(0, x)
	return show(b)
}
func A39(x, y int) int {
	as := []Acc{{Bal: x}, {Bal: y}}
	a := &as[x&1]
	a.Take(3)
	n := a.Get()
	a.Take(n)
	return show(Bank{As: as})
}
func A40(x, y int) int {
	as := []Acc{{Bal: x}, {Bal: y}}
	for i := range 3 {
		a := &as[i&1]
		touch(a, i)
	}
	return show(Bank{As: as})
}
