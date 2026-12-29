// Package lent gives the address of a local struct to functions that change it,
// also twice in one call.
package lent

type Acc struct {
	bal  int
	used [3]uint16
	log  []int
	name string
}

func (a *Acc) Merge(b *Acc)     { a.bal += b.bal }
func (a *Acc) Twice(b *Acc) int { a.bal = 1; b.bal += 2; a.bal *= 3; return b.bal }
func (a *Acc) Clear() {
	for i := range a.used {
		a.used[i] = 0
	}
}
func (a *Acc) Note(b *Acc, n int) { a.log = append(a.log, n); b.log = append(b.log, n+1) }
func (a *Acc) Same(b *Acc) bool   { return a == b }
func (a *Acc) Bal() *int          { return &a.bal }
func set(p, q *int) int           { *p = 1; *q = 2; return *p }

func Self(x int) (int, int) { a := Acc{bal: x}; n := a.Twice(&a); return n, a.bal }
func Other(x int) (int, int) {
	a, b := Acc{bal: x}, Acc{bal: 5}
	n := a.Twice(&b)
	return n, a.bal*100 + b.bal
}
func SelfArg(a Acc) (int, int) { n := a.Twice(&a); return n, a.bal }
func Both(a, b Acc) (int, int, int) {
	n := a.Twice(&b)
	b.Merge(&a)
	a.Merge(&a)
	return n, a.bal, b.bal
}
func Cleared(a Acc, x uint16) (uint16, uint16) {
	b := a
	a.used[1] = x
	a.Clear()
	return a.used[1], b.used[1]
}
func Notes(x int) (int, int) { a := Acc{}; a.Note(&a, x); return len(a.log), a.log[1] }
func Notes2(x int) (int, int) {
	a := Acc{log: make([]int, 0, 4)}
	b := a
	a.Note(&b, x)
	return a.log[0], b.log[0]
}
func Notes3(x int) (int, int) {
	a, b := Acc{}, Acc{}
	a.Note(&b, x)
	b.Note(&a, x+5)
	return a.log[1], b.log[1]
}
func IsSame() (bool, bool) { a, b := Acc{}, Acc{}; return a.Same(&a), a.Same(&b) }
func Ptr(x int) (int, int) {
	a := Acc{bal: x}
	*a.Bal() += 4
	n := set(a.Bal(), &a.bal)
	return n, a.bal
}
func Pick(x int) int {
	a, b := Acc{bal: 1}, Acc{bal: 2}
	p := &a
	if x > 0 {
		p = &b
	}
	p.bal = x
	return a.bal*10 + b.bal
}
func Pick2(x int) int {
	a, b := Acc{bal: 1}, Acc{bal: 2}
	p := &a
	if x > 0 {
		p = &b
	}
	p.Merge(&a)
	return a.bal*10 + b.bal
}
func Loop(x int) int {
	a := Acc{}
	for i := range 4 {
		b := Acc{bal: i}
		a.Merge(&b)
		b.Merge(&a)
		if b.bal == x {
			break
		}
	}
	return a.bal
}
func Copy(x int) (int, int) {
	a := Acc{bal: x}
	p := &a
	c := *p
	p.bal++
	c.Merge(p)
	return a.bal, c.bal
}
func Swap(x int) (int, int) {
	a, b := Acc{bal: x}, Acc{bal: 3}
	p, q := &a, &b
	*p, *q = *q, *p
	p.Merge(q)
	return a.bal, b.bal
}
func Lit(x int) int {
	a := Acc{bal: x}
	add := func(b *Acc) { b.Merge(&a); a.bal++ }
	add(&a)
	c := Acc{}
	add(&c)
	return a.bal*100 + c.bal
}
