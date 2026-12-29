package lentout

// Readers, cursors and pointers to parts of memory that code from outside gets.

import (
	"bytes"
	"encoding/binary"
	"io"
)

type T interface {
	Save(b []byte) error
	Int(p *acc) int
	Each(f func(x int) bool) error
	Ints(xs []int) int
}
type acc struct{ N, M int }
type cur struct {
	data []byte
	pos  int
}

func (c *cur) take() byte {
	if c.pos >= len(c.data) {
		return 0
	}
	c.pos++
	return c.data[c.pos-1]
}

func ReaderAfter(s T, n byte) int {
	b := []byte{n, 2, 3}
	r := bytes.NewReader(b)
	s.Save(b)
	x, _ := io.ReadAll(r)
	return int(x[0])
}
func LimitedAfter(s T, n byte) int {
	b := []byte{n, 2, 3}
	r := io.LimitReader(bytes.NewReader(b), 2)
	s.Save(b)
	x, _ := io.ReadAll(r)
	return int(x[0])
}
func StructAfter(s T, n byte) int {
	b := []byte{n, 2, 3, 4}
	r := bytes.NewReader(b)
	s.Save(b)
	var v struct{ A uint16 }
	binary.Read(r, binary.BigEndian, &v)
	return int(v.A)
}
func CursorAfter(s T, n byte) int {
	b := []byte{n, 2, 3}
	c := &cur{data: b}
	c.take()
	s.Save(b)
	return int(c.take())
}
func ViewAfter(s T, n byte) int {
	c := &cur{data: []byte{n, 2, 3}}
	v := c.data[1:]
	s.Save(v)
	return int(c.take())
}
func FieldAfter(s T, n int) int {
	a := acc{n, 2}
	p := &a.N
	s.Int(&a)
	return *p
}
func FieldPtr(s T, n int) int {
	a := acc{n, 2}
	p := &a.N
	_ = s.Each(func(x int) bool { *p += x; return true })
	return a.N
}
func ElemPtr(s T, n int) int {
	xs := []acc{{n, 1}, {2, 3}}
	p := &xs[1]
	_ = s.Each(func(x int) bool { p.N += x; return true })
	return xs[1].N
}
func ElemAfter(s T, n int) int {
	xs := []acc{{n, 1}, {2, 3}}
	p := &xs[1]
	s.Int(p)
	return xs[1].N
}
func CursorIn(s T, b []byte) int {
	c := &cur{data: b}
	t := 0
	_ = s.Each(func(x int) bool { t += int(c.take()); return c.pos < len(c.data) })
	return t*10 + c.pos
}
func ReverseAfter(s T, a, b int) int {
	xs := []int{a, b, 3}
	s.Ints(xs)
	for i, j := 0, len(xs)-1; i < j; i, j = i+1, j-1 {
		xs[i], xs[j] = xs[j], xs[i]
	}
	return xs[0]
}
func ReadInto(s T, d []byte) int {
	var buf [4]byte
	n, _ := io.ReadFull(bytes.NewReader(d), buf[:])
	s.Save(buf[:])
	return int(buf[0]) + n
}
func ReadThen(s T, d []byte) int {
	buf := make([]byte, 4)
	n, _ := io.ReadFull(bytes.NewReader(d), buf)
	if s.Save(buf) != nil {
		return -1
	}
	return n
}
