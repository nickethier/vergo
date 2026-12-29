// Package parts reaches a field of a local struct by the struct, a pointer to the
// field and an interface, while calls change it.
package parts

type E struct{ k int }
type D struct {
	n  int
	in E
	xs []int
}
type I interface{ get() int }
type S interface{ set(int) }
type G interface {
	get() int
	set(int)
}

func (d *D) get() int          { return d.in.k }
func (d *D) set(v int)         { d.in.k = v }
func (d *D) add(v int)         { d.xs = append(d.xs, v) }
func (e *E) o1(i I, v int) int { e.k = v; a := i.get(); e.k++; return a*10 + i.get() }
func (e *E) o2(s S, v int) int { e.k = v; s.set(v * 2); return e.k }
func (e *E) o3(g G, v int) int {
	old := e.k
	for i := 0; i < 3; i++ {
		e.k += v
		g.set(g.get() + 1)
	}
	return e.k - old
}
func (d *D) o4(e *E, v int) int { d.in.k = v; e.k += 3; return d.in.k }
func (d *D) o5(i I, v int) int  { d.in = E{v}; return i.get() }
func (d *D) o6(g *D, v int) int {
	d.add(v)
	g.add(v + 1)
	s := 0
	for i, x := range d.xs {
		s += x * (i + 1)
	}
	return s*100 + len(g.xs)
}

func B1(x, v int) int { d := &D{n: x, in: E{x}}; return d.in.o1(d, v) }
func B2(x, v int) int { d := &D{n: x, in: E{x}}; return d.in.o2(d, v) + d.in.k }
func B3(x, v int) int { d := &D{n: x, in: E{x}}; return d.in.o3(d, v) + d.get() }
func B4(x, v int) int { d := &D{n: x, in: E{x}}; return d.o4(&d.in, v) + d.in.k }
func B5(x, v int) int { d := &D{n: x, in: E{x}}; return d.o5(d, v) }
func B6(x, v int) int { d := &D{n: x, xs: []int{x}}; return d.o6(d, v) + len(d.xs) }
func B7(x, v int) int { d := &D{in: E{x}}; e := &d.in; var i I = d; e.k = v; return i.get()*2 + d.in.k }
func B8(x, v int) int {
	d := &D{in: E{x}}
	var i I = d
	d = &D{in: E{v}}
	d.set(5)
	return i.get()*2 + d.in.k
}
func B9(x, v int) int {
	d := &D{in: E{x}}
	c := *d
	e := &c.in
	e.k = v
	return d.in.o1(&c, x) + e.k + d.in.k
}
func C1(x, v int) int { d := &D{in: E{x}}; k := d; k.set(v); return d.in.o2(k, 3) + k.get() }
func C2(d *D, v int) int {
	if d == nil {
		return 0
	}
	return d.in.o1(d, v) + d.in.k
}
func C3(d *D, v int) int {
	if d == nil {
		return 0
	}
	return d.in.o3(d, v%100) + d.get()
}
func (e *E) o7(i I) int { e.k = 7; defer func() { e.k = 9 }(); return i.get() }
func C4(x int) int      { d := &D{n: x, in: E{x}}; return d.in.o7(d) + d.in.k }
func (e *E) o8(d D) int { e.k = 7; return d.get() }
func C5(x int) int      { d := &D{n: x, in: E{x}}; return d.in.o8(*d) }
