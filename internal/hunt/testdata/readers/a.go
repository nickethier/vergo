package p

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"strings"
)

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}
func code(err error) int {
	switch {
	case err == nil:
		return 0
	case err == io.EOF:
		return 1
	case errors.Is(err, io.ErrUnexpectedEOF):
		return 2
	}
	return 3
}

func ReadTwo(d []byte) (int, int, int) {
	r := bytes.NewReader(d)
	a, _ := r.ReadByte()
	b, err := r.ReadByte()
	return int(a), int(b), code(err)
}
func one(r io.ByteReader) (byte, error) { return r.ReadByte() }
func Via(d []byte) (byte, int)          { b, err := one(bytes.NewReader(d)); return b, code(err) }
func SVia(d string) (byte, int)         { b, err := one(strings.NewReader(d)); return b, code(err) }
func as(r io.Reader) (byte, error) {
	br, ok := r.(io.ByteReader)
	if !ok {
		br = bufio.NewReader(r)
	}
	return br.ReadByte()
}
func As(d []byte) (byte, int) { b, err := as(bytes.NewReader(d)); return b, code(err) }
func seek(r io.ByteReader) int {
	n := 0
	if _, ok := r.(io.ByteScanner); ok {
		n += 1
	}
	if _, ok := r.(io.Closer); ok {
		n += 2
	}
	if _, ok := r.(*bytes.Reader); ok {
		n += 4
	}
	if _, ok := r.(*strings.Reader); ok {
		n += 8
	}
	if r == nil {
		n += 16
	}
	return n
}
func SeekB(d []byte) int { return seek(bytes.NewReader(d)) }
func SeekS(d string) int { return seek(strings.NewReader(d)) }
func sw(r io.Reader) int {
	switch v := r.(type) {
	case nil:
		return 9
	case *strings.Reader:
		b, _ := v.ReadByte()
		return int(b)
	case io.Closer:
		return 7
	case io.ByteReader:
		b, _ := v.ReadByte()
		return -int(b)
	}
	return 5
}
func SwB(d []byte) int { return sw(bytes.NewReader(d)) }
func SwS(d string) int { return sw(strings.NewReader(d)) }
func Uv(d []byte) (uint64, int) {
	v, err := binary.ReadUvarint(bytes.NewReader(d))
	return v, code(err)
}
func Sv(d []byte) (int64, int) { v, err := binary.ReadVarint(bytes.NewReader(d)); return v, code(err) }
func Uv2(d []byte) (uint64, uint64, int) {
	r := bytes.NewReader(d)
	v, err := binary.ReadUvarint(r)
	if err != nil {
		return v, 0, 10 + code(err)
	}
	w, err := binary.ReadUvarint(r)
	return v, w, code(err)
}
func Count(d []byte) (n int) {
	r := bytes.NewReader(d)
	for {
		_, err := r.ReadByte()
		if err == io.EOF {
			return n
		}
		if err != nil {
			return -1
		}
		n++
	}
}
func UnreadIt(d []byte) (byte, int) {
	r := bytes.NewReader(d)
	r.ReadByte()
	r.UnreadByte()
	b, err := r.ReadByte()
	return b, code(err)
}
func Swap(d, e []byte) (byte, byte) {
	var r io.ByteReader = bytes.NewReader(d)
	q := r
	r = bytes.NewReader(e)
	a, _ := r.ReadByte()
	b, _ := q.ReadByte()
	return a, b
}
func Same(d []byte) (byte, byte) {
	var r io.ByteReader = bytes.NewReader(d)
	q := r
	a, _ := r.ReadByte()
	b, _ := q.ReadByte()
	return a, b
}
func fn(f func() (byte, error)) (byte, error) { f(); return f() }
func meth(r io.ByteReader) (byte, error)      { return fn(r.ReadByte) }
func Meth(d []byte) (byte, int)               { b, err := meth(bytes.NewReader(d)); return b, code(err) }
func Clos(d []byte) (byte, int) {
	var r io.ByteReader = bytes.NewReader(d)
	f := func() (byte, error) { return r.ReadByte() }
	f()
	b, err := f()
	return b, code(err)
}

type cur struct {
	d   []byte
	at  int
	err error
}

func (c *cur) next() byte {
	if c.err != nil {
		return 0
	}
	if c.at >= len(c.d) {
		c.err = io.ErrUnexpectedEOF
		return 0
	}
	c.at++
	return c.d[c.at-1]
}
func Sticky(d []byte) (int, int) {
	c := cur{d: d}
	a := c.next()
	b := c.next()
	return int(a) + int(b), code(c.err)
}
func StickyLoop(d []byte, k uint8) (int, int) {
	c := &cur{d: d}
	s := 0
	for range k % 5 {
		s += int(c.next())
	}
	return s, code(c.err)
}
func StickyRead(d []byte) int { c := cur{d: d}; return code(c.err) + int(c.next()) }
func StickyRead2(d []byte) int {
	c := cur{d: d}
	e := c.err
	c.next()
	c.next()
	return code(e)*10 + code(c.err)
}
func (c *cur) fail(e error) error { old := c.err; c.err = e; return old }
func FailOld(d []byte) int {
	c := cur{d: d}
	c.next()
	a := c.fail(io.EOF)
	b := c.fail(nil)
	return code(a)*100 + code(b)*10 + code(c.err)
}
func newCur(d []byte) (*cur, error) {
	if len(d) == 0 {
		return nil, io.EOF
	}
	if d[0] == 0 {
		return nil, errors.New("zero")
	}
	return &cur{d: d}, nil
}
func Made(d []byte) (int, int) {
	c, err := newCur(d)
	if err == io.EOF {
		return -1, 0
	}
	if err != nil {
		return -2, code(err)
	}
	return int(c.next()), code(c.err)
}
func Made2(d []byte) (int, int) {
	c, err := newCur(d)
	if err != nil {
		return -2, code(err)
	}
	c.next()
	c.next()
	return c.at, code(c.err)
}

type own struct {
	d  []byte
	at int
}

func (o *own) ReadByte() (byte, error) {
	if o.at < 0 || o.at >= len(o.d) {
		return 0, io.EOF
	}
	o.at++
	return o.d[o.at-1], nil
}

type outer struct {
	in own
	n  int
}

func PartI(d []byte) (byte, int, int) {
	o := outer{in: own{d: d}}
	o.n++
	one(&o.in)
	b, err := one(&o.in)
	return b, code(err), o.in.at
}
func keep(r io.ByteReader) io.ByteReader { return r }
func Kept(d []byte) (byte, byte) {
	r := bytes.NewReader(d)
	q := keep(r)
	a, _ := q.ReadByte()
	b, _ := r.ReadByte()
	return a, b
}
func both(a, b io.ByteReader) int {
	x, _ := a.ReadByte()
	y, _ := b.ReadByte()
	return int(x)*256 + int(y)
}
func Both(d []byte) int     { r := bytes.NewReader(d); return both(r, r) }
func Both2(d, e []byte) int { return both(bytes.NewReader(d), bytes.NewReader(e)) }
func NilP() int             { var r *bytes.Reader; return seek(r) }
func reas(r io.ByteReader, d []byte) int {
	a, _ := r.ReadByte()
	r = bytes.NewReader(d)
	b, _ := r.ReadByte()
	return int(a)*256 + int(b)
}
func Reas(d, e []byte) int {
	r := bytes.NewReader(d)
	x := reas(r, e)
	y, _ := r.ReadByte()
	return x*256 + int(y)
}
func Cond(d, e []byte, c bool) int {
	var r io.ByteReader = bytes.NewReader(d)
	if c {
		r = bytes.NewReader(e)
	}
	b, _ := r.ReadByte()
	return int(b)
}
func OkAgain(d []byte) int {
	r := io.Reader(bytes.NewReader(d))
	_, ok := r.(io.ByteReader)
	n := b2i(ok)
	_, ok = r.(io.Closer)
	return n*2 + b2i(ok)
}
func Shadow(d []byte) int {
	var r io.Reader = bytes.NewReader(d)
	if r, ok := r.(io.ByteReader); ok {
		b, _ := r.ReadByte()
		return int(b)
	} else {
		_ = r
		return -1
	}
}
func LoopRe(d []byte) int {
	s := 0
	for i := range 3 {
		var r io.ByteReader = bytes.NewReader(d)
		for range i {
			r.ReadByte()
		}
		b, _ := r.ReadByte()
		s = s*7 + int(b)
	}
	return s
}
func Defer(d []byte) (n int) {
	var r io.ByteReader = bytes.NewReader(d)
	defer r.ReadByte()
	b, _ := r.ReadByte()
	return int(b)
}

// Bounds wider than an int on 386.
func WideLow(s string, a int64) string      { return s[a:] }
func WideHigh(s string, a int64) string     { return s[:a] }
func WideBoth(s string, a, b uint64) string { return s[a:b] }
func WideWraps(s string, a int64) string    { return s[a+1<<32:] }
func WideEdge(s string, a uint64) string    { return s[a%2+1<<31:] }
func WideBytes(d []byte, a, b int64) []byte { return d[a:b] }
func WideMake(n int64) int                  { return len(make([]byte, n%8)) }
func WideNear(s string, a uint8) (int, string) {
	n := int64(a % 8)
	return int(n), s[n:]
}

// One function gets readers of two types.
func TwoTypes(d []byte, s string) (byte, byte) {
	a, _ := one(bytes.NewReader(d))
	b, _ := one(strings.NewReader(s))
	return a, b
}
