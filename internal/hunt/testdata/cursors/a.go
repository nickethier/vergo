// Package p has cursors, and calls whose order matters.
package p

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"strings"
)

type cur struct {
	data []byte
	pos  int
	err  error
	seen map[string]int
	tag  [3]byte
}

var errEnd = errors.New("end")

func (c *cur) take(n int) []byte {
	if c.err != nil || n < 0 || n > len(c.data)-c.pos {
		if c.err == nil {
			c.err = errEnd
		}
		return nil
	}
	b := c.data[c.pos : c.pos+n]
	c.pos += n
	return b
}
func (c *cur) u8() byte {
	b := c.take(1)
	if b == nil {
		return 0
	}
	return b[0]
}
func (c *cur) into(b []byte) int { return copy(b, c.take(len(b))) }

// The order of calls in one statement.
func Order1(data []byte) (int, int) {
	c := &cur{data: data}
	x := int(c.u8()) - int(c.u8())*2 + c.pos
	return x, c.pos
}
func Order2(data []byte) [3]int {
	c := &cur{data: data}
	return [3]int{int(c.u8()), int(c.u8()), int(c.u8())}
}
func Order3(data []byte) (byte, byte, int) {
	c := &cur{data: data}
	a, b := c.u8(), c.u8()
	a, b = b, a
	return a, b, c.pos
}
func add(a, b byte, p int) int { return int(a)*1000 + int(b)*10 + p }
func Order4(data []byte) int {
	c := &cur{data: data}
	return add(c.u8(), c.u8(), 3) + add(0, c.u8(), 1)
}
func Order5(data []byte) (r int) {
	c := &cur{data: data}
	if c.u8() > 3 && c.u8() > 3 || c.u8() == 1 {
		r = 100
	}
	return r + c.pos
}
func Order6(data []byte) int {
	c := &cur{data: data}
	s := 0
	for i := 0; i < int(c.u8())%5; i++ {
		s += c.pos
	}
	return s
}
func Order7(data []byte) int {
	c := &cur{data: data}
	switch c.u8() {
	case c.u8():
		return 1
	case c.u8(), c.u8():
		return 2 + c.pos*10
	default:
		return c.pos
	}
}

// Buffers.
func Buf1(data []byte) ([3]byte, int, bool) {
	c := &cur{data: data}
	n := c.into(c.tag[:2])
	c.tag[2] = byte(n)
	t := c.tag
	c.into(c.tag[1:])
	return t, int(c.tag[1]) + c.pos, c.err != nil
}
func Buf2(data []byte) []byte {
	c := &cur{data: data}
	b := make([]byte, 5)
	k := c.into(b[1:3])
	c.into(b[k+1:])
	return b
}
func Buf3(data []byte) ([]byte, []byte) {
	c := &cur{data: data}
	b := make([]byte, 2)
	c.into(b)
	d := append([]byte(nil), b...)
	c.into(b)
	return b, d
}
func Buf4(data []byte) (out [][]byte, n int) {
	c := &cur{data: data}
	for c.err == nil {
		b := make([]byte, 2)
		n += c.into(b)
	}
	return nil, n
}
func Buf5(data []byte) uint32 {
	c := &cur{data: data}
	var b [4]byte
	var sum uint32
	for range 3 {
		c.into(b[:])
		sum = sum*3 + binary.LittleEndian.Uint32(b[:])
	}
	return sum
}

// Maps in the changed struct.
func (c *cur) count(k string) int { c.seen[k]++; return c.seen[k] }
func Map1(data []byte, keys []string) (int, int) {
	c := &cur{data: data, seen: map[string]int{}}
	for _, k := range keys {
		c.count(k)
		c.u8()
	}
	return c.seen["a"], len(c.seen) + c.pos
}
func Map2(data []byte, m map[string][]byte) (int, byte) {
	c := &cur{data: m["x"]}
	a := c.u8()
	c.data = m["y"]
	return c.pos, a + c.u8()
}
func Map3(k string) (n int) {
	c := &cur{}
	n = c.seen[k] + len(c.data)
	c.u8()
	return n + c.pos
}

// Readers.
func Read1(s string) (string, int) {
	r := strings.NewReader(s)
	b := make([]byte, 3)
	n, _ := r.Read(b)
	k, _ := r.Read(b[n:])
	return string(b), n*10 + k
}
func Read2(data []byte, n int64) (int, int64) {
	r := bytes.NewReader(data)
	l := &io.LimitedReader{R: r, N: n}
	b, _ := io.ReadAll(l)
	return len(b)*100 + r.Len(), l.N
}
func Read3(data []byte, n int64) (int, byte, error) {
	r := bytes.NewReader(data)
	b, err := io.ReadAll(io.LimitReader(io.LimitReader(r, n), 3))
	x, e2 := r.ReadByte()
	if err != nil {
		return 0, 0, err
	}
	return len(b), x, e2
}
func Read4(data []byte) (uint16, int32, bool, int8, bool) {
	r := bytes.NewReader(data)
	var v struct {
		A uint16
		B int32
		C bool
		D int8
	}
	err := binary.Read(r, binary.BigEndian, &v)
	return v.A, v.B, v.C, v.D, err == io.ErrUnexpectedEOF
}

type Pt struct{ X, Y int16 }
type Seg struct {
	A, B Pt
	W    [2]uint16
}

func Read5(data []byte) (Seg, bool, int) {
	r := bytes.NewReader(data)
	s := Seg{A: Pt{1, 2}}
	err := binary.Read(r, binary.LittleEndian, &s)
	return s, errors.Is(err, io.EOF), r.Len()
}
func Read6(data []byte) (Pt, int64, bool) {
	r := bytes.NewReader(data)
	var p Pt
	var n int64
	var b bool
	if binary.Read(r, binary.BigEndian, &p.Y) != nil {
		return p, n, b
	}
	_ = binary.Read(r, binary.BigEndian, &n)
	_ = binary.Read(r, binary.BigEndian, &b)
	return p, n, b
}
func Read7(data []byte) (out []uint16) {
	r := bytes.NewReader(data)
	for r.Len() > 0 {
		var x uint16
		if err := binary.Read(r, binary.LittleEndian, &x); err != nil {
			return append(out, 1)
		}
		out = append(out, x)
	}
	return out
}

func peek(r io.Reader) (byte, error) {
	br, ok := r.(io.ByteReader)
	if !ok {
		return 0, errEnd
	}
	return br.ReadByte()
}
func Read8(data []byte) (byte, byte, int, bool) {
	r := bytes.NewReader(data)
	a, _ := peek(r)
	_ = r.UnreadByte()
	b, err := peek(r)
	_, e2 := peek(io.LimitReader(r, 1))
	return a, b, r.Len(), err == nil && e2 != nil
}

type wrapped struct {
	io.Reader
	n int
}

func Read9(data []byte) (int, int) {
	r := bytes.NewReader(data)
	w := &wrapped{Reader: r}
	b := make([]byte, 2)
	k, _ := io.ReadFull(w, b)
	w.n += k
	return w.n, r.Len()
}

// Writes to an argument.
func rev(b []byte) {
	for i, j := 0, len(b)-1; i < j; i, j = i+1, j-1 {
		b[i], b[j] = b[j], b[i]
	}
}
func Arg1(data []byte) []byte {
	b := append([]byte(nil), data...)
	rev(b)
	return b
}
func Arg2(data []byte) []byte {
	b := append([]byte(nil), data...)
	if len(b) > 3 {
		rev(b[1:3])
	}
	return b
}
func scale(xs []int, by int) (sum int) {
	for i := range xs {
		xs[i] *= by
		sum += xs[i]
	}
	return
}
func Arg3(xs []int) (int, []int) {
	ys := make([]int, len(xs))
	copy(ys, xs)
	s := scale(ys, 3)
	return s + len(xs), ys
}
func Arg4(xs []int) ([]int, int) {
	ys := append([]int{1}, xs...)
	return ys, scale(ys, 2) + ys[0]
}
func putAt(b []byte, i int, v uint16) { binary.BigEndian.PutUint16(b[i:], v) }
func Arg5(v, w uint16) []byte {
	b := make([]byte, 6)
	putAt(b, 1, v)
	putAt(b, 3, w)
	return b
}
func Arg6(v uint32, i uint8) []byte {
	var b [8]byte
	binary.LittleEndian.PutUint32(b[i%8:], v)
	return b[:]
}
