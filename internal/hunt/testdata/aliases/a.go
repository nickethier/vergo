// Package p tries to reach one struct or slice by two ways while a call changes it.
package p

import "bytes"

type D struct {
	buf []byte
	n   int
	in  E
}
type E struct{ k int }

func (d *D) set(b []byte) byte { d.buf[0] = 9; return b[0] }
func Al1(x byte) byte {
	d := &D{buf: make([]byte, 3)}
	d.buf[1] = x
	return d.set(d.buf)
}
func Al2(x byte) byte {
	d := &D{buf: make([]byte, 3)}
	b := d.buf
	return d.set(b)
}
func (d *D) set2(b []byte) byte { d.buf[0] = 9; b[0]++; return d.buf[0] }
func Al3(x byte) byte {
	d := &D{buf: make([]byte, 3)}
	return d.set2(d.buf)
}
func (d *D) bump(e *E) int { d.in.k += 2; e.k *= 3; return d.in.k }
func Al4(x int) int {
	d := &D{n: x, in: E{x}}
	return d.bump(&d.in)
}
func (e *E) over(d *D) int { e.k = 7; return d.in.k }
func Al5(x int) int {
	d := &D{n: x, in: E{x}}
	return d.in.over(d)
}
func merge(a, b *D) int   { a.n += b.n; b.n++; return a.n }
func Al6(x int) int       { d := &D{n: x}; return merge(d, d) }
func (d *D) look(e E) int { d.in.k = 5; return e.k }
func Al7(x int) int       { d := &D{in: E{x}}; return d.look(d.in) }
func two(a, b *bytes.Reader) int {
	x, _ := a.ReadByte()
	y, _ := b.ReadByte()
	return int(x)*256 + int(y)
}
func Al8(data []byte) int      { r := bytes.NewReader(data); return two(r, r) }
func fillTwo(a, b []byte) byte { a[0] = 1; b[0] = 2; return a[0] }
func Al9() byte                { b := make([]byte, 3); return fillTwo(b, b) }
func Al10() (byte, byte)       { b := make([]byte, 3); return fillTwo(b[1:], b[:1]), b[1] }
func (d *D) sum(f D) int       { d.buf[0] = 4; return int(f.buf[0]) }
func Al11(x byte) int          { d := &D{buf: []byte{x, 2}}; return d.sum(*d) }

type H struct {
	d *D
	b []byte
}

func (h *H) w() byte      { h.d.buf[0] = 7; return h.b[0] }
func Al12(x byte) byte    { b := []byte{x}; h := &H{d: &D{buf: b}, b: b}; return h.w() }
func Al13(x byte) byte    { d := &D{buf: []byte{x}}; h := &H{d: d, b: d.buf}; return h.w() }
func Al14(x byte) byte    { d := &D{buf: []byte{x}}; e := *d; d.buf[0] = 3; return e.buf[0] }
func Al15(xs []byte) byte { d := &D{buf: xs}; d.buf[0] = 3; return xs[0] }
func (d *D) grow() []byte { d.buf = append(d.buf, 1); d.buf[0] = 5; return d.buf[:1] }
func Al16(x byte) (byte, byte) {
	d := &D{buf: []byte{x}}
	b := d.grow()
	d.buf[0]++
	return b[0], d.buf[0]
}

type Ho struct{ d *D }

func (e *E) over2(h *Ho) int        { e.k = 7; return h.d.in.k }
func Al17(x int) int                { d := &D{n: x, in: E{x}}; h := &Ho{d: d}; return d.in.over2(h) }
func Al18(d *D, h *Ho) int          { return d.in.over2(h) }
func Al19(d *D) int                 { return d.in.over(d) }
func (e *E) over3(f func() int) int { e.k = 7; return f() }
func Al20(x int) int                { d := &D{n: x, in: E{x}}; return d.in.over3(func() int { return d.in.k }) }

type I interface{ get() int }

func (d *D) get() int         { return d.in.k }
func (e *E) over4(i I) int    { e.k = 7; return i.get() }
func Al21(x int) int          { d := &D{n: x, in: E{x}}; return d.in.over4(d) }
func Al22(x int) int          { d := &D{n: x, in: E{x}}; m := []*D{d}; return d.in.over5(m) }
func (e *E) over5(i []*D) int { e.k = 7; return i[0].in.k }
