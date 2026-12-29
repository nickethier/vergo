package combined

// Helpers that write to lists and buffers, where the order of the calls matters.

import (
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"strings"
)

func wr(buf []byte, off int, v byte) int {
	if off >= len(buf) {
		return off
	}
	buf[off] = v
	return off + 1
}
func wr2(buf []byte, off *int, v byte) {
	if *off < len(buf) {
		buf[*off] = v
		*off++
	}
}
func swap(xs []int, i, j int)    { xs[i], xs[j] = xs[j], xs[i] }
func set(xs []int, i, v int) int { old := xs[i]; xs[i] = v; return old }
func tail(xs []int) []int        { return xs[1:] }
func both(a, b []int) int        { a[0] = 1; b[0] = 2; return a[0]*10 + b[0] }

func J2(v byte) []byte {
	b := make([]byte, 4)
	o := 0
	wr2(b, &o, v)
	wr2(b, &o, b[0]+1)
	wr2(b, &o, byte(o))
	return b
}
func J8(a int) int {
	xs := []int{a, 2, 3}
	for i := range xs {
		if i > 0 {
			xs[i] += set(xs, i-1, i)
		}
	}
	return xs[0]*100 + xs[1]*10 + xs[2]
}
func J12(a int) (xs []int, n int) {
	xs = []int{a, 2}
	n = set(xs, 0, 4)
	xs, n = append(xs, n), len(xs)
	return
}
func J13(a, k int) int {
	xs := []int{a, 2, 3}
	i := k & 1
	i, xs[i] = 2, 9
	return xs[0]*100 + xs[1]*10 + i
}
func J14(a, k int) int {
	xs := []int{a & 1, 1, 0}
	xs[0], xs[xs[0]] = 2, 3
	return xs[0]*100 + xs[1]*10 + xs[2]
}
func J15(a, k int) int {
	xs := []int{a & 1, 1, 0}
	old := xs
	xs[1]++
	xs = slices.Clone(xs)
	xs[0] = 8
	return old[0]*100 + old[1]*10 + xs[1]
}
func J17(xs0 []int, k int) (int, []int) {
	xs := slices.Clone(xs0)
	n := 0
loop:
	for i := range xs {
		switch {
		case xs[i] == k:
			xs[i] = 0
			fallthrough
		case xs[i] < 0:
			n++
			continue loop
		case xs[i] > 100:
			break loop
		}
		xs[i]++
	}
	return n, xs
}

type enc struct {
	buf   []byte
	off   int
	err   error
	names map[string]int
}

func (e *enc) u8(v byte) *enc {
	if e.err != nil {
		return e
	}
	if e.off >= len(e.buf) {
		e.err = fmt.Errorf("full at %d", e.off)
		return e
	}
	e.buf[e.off] = v
	e.off++
	return e
}
func (e *enc) u16(v uint16) *enc {
	if e.err == nil && e.off+2 > len(e.buf) {
		e.err = errors.New("short")
	}
	if e.err != nil {
		return e
	}
	binary.BigEndian.PutUint16(e.buf[e.off:], v)
	e.off += 2
	return e
}
func (e *enc) name(s string) {
	if p, ok := e.names[s]; ok {
		e.u16(uint16(p) | 0xC000)
		return
	}
	if e.names == nil {
		e.names = map[string]int{}
	}
	e.names[s] = e.off
	e.u8(byte(len(s)))
	for i := range len(s) {
		e.u8(s[i])
	}
}
func K2(buf []byte, a byte) (int, error) {
	e := enc{buf: buf}
	e.u8(a)
	e.u16(uint16(a) * 3)
	return e.off, e.err
}
func K6(a byte) (byte, int) {
	e := &enc{buf: make([]byte, 3)}
	g := e.u8(a)
	g.off = 0
	g.u8(a + 1)
	return e.buf[0], e.off
}
func K7(a byte, n int) []byte {
	e := &enc{buf: make([]byte, 5)}
	for i := range n & 7 {
		if e.u8(a+byte(i)).err != nil {
			break
		}
	}
	return e.buf[:e.off]
}
func K8(p *enc, a byte) (int, bool) {
	p.u8(a)
	q := *p
	q.u8(a + 1)
	return p.off*10 + q.off, p.err == nil && q.err == nil && p.buf[q.off-1] == a+1
}
func K9(p *enc, xs []byte) (int, error) {
	for _, x := range xs {
		p.u8(x)
	}
	n := p.off
	p.off = 0
	return n, p.err
}

type rec struct {
	K string
	V []int
	F func([]int) []int
}

func (r rec) run() rec {
	if r.F != nil {
		r.V = r.F(r.V)
	}
	return r
}
func sumOf(xs []int) (n int) {
	for i, x := range xs {
		n += x * (i + 1)
	}
	return
}
func K14(copyOf, append_ int) int {
	cap_ := []int{copyOf, append_}
	made := set(cap_, 0, 3)
	items := cap_[0]
	return made*10 + items
}
func K15(b0 int, len0 int) int {
	x, x1, x2 := []int{b0, len0}, 1, 2
	{
		x := set(x, 0, x1)
		x1 := set([]int{x}, 0, x2)
		x2 = x1 + x
	}
	return x[0]*10 + x2
}
func K16(s string) (string, int) {
	b := []byte(s)
	n := 0
	for i := range b {
		if b[i] == 'a' {
			n = wr(b, i, 'z')
		}
	}
	return strings.ToUpper(string(b)), n
}
