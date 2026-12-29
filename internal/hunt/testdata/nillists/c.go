package nillists

import (
	"bytes"
	"encoding/binary"
	"io"
	"slices"
)

// Inserted is nil only if xs is nil and nothing is inserted.
func Inserted(xs []int, i int, more bool) (bool, []int) {
	if i < 0 || i > len(xs) {
		return xs == nil, xs
	}
	var ys []int
	if more {
		ys = slices.Insert(xs, i, 7, i)
	} else {
		ys = slices.Insert(xs, i)
	}
	return ys == nil, ys
}

func InsertedAll(xs, vs []int) (bool, int) {
	ys := slices.Insert(xs, 0, vs...)
	return ys == nil, len(ys)
}

func Compacted(xs []int) (bool, int) {
	ys := slices.Compact(xs)
	return ys == nil, len(ys)
}

func Doubled(xs []int) (bool, []int) {
	for i := range xs {
		xs[i] *= 2
	}
	return xs == nil, xs
}

func doubled(xs []int) []int {
	for i := range xs {
		xs[i] += 3
	}
	return xs
}

func DoubledAway(xs []int) (bool, []int) {
	ys := doubled(xs)
	return ys == nil, ys
}

// RuleOwn writes to its own input, which may be empty.
func RuleOwn(xs []int) bool {
	if len(xs) > 0 {
		xs[0] = 5
	}
	return xs == nil || len(xs) > 0
}

// These change their own list in place, which the model does with copies.
func Put(b []byte, i int) (bool, int) {
	if i >= 0 && i < len(b) {
		b[i] = 1
	}
	return b == nil, total(b)
}

func put(b []byte, i int, v byte) {
	if i >= 0 && i < len(b) {
		b[i] = v
	}
}

func PutTwice(b []byte, i int) (bool, int) {
	put(b, i, 1)
	put(b, 0, 2)
	return b == nil, total(b)
}

func CopyInto(b []byte, s string) (bool, int) {
	n := copy(b, s)
	return b == nil, n + total(b)
}

func CopyLater(b []byte, s string) (bool, int) {
	if len(b) == 0 {
		return b != nil, 0
	}
	copy(b[1:], s)
	return b == nil, total(b)
}

func CopyPart(b, c []byte) (bool, bool) {
	copy(b[len(b)/2:], c)
	put(b, 1, 3)
	return b == nil, c == nil
}

func ReadInto(data, b []byte) (bool, bool) {
	r := bytes.NewReader(data)
	n, err := io.ReadFull(r, b)
	return b == nil, err == nil && n == len(b)
}

func ReadPart(data, b []byte) (bool, int) {
	r := bytes.NewReader(data)
	if _, err := io.ReadFull(r, b[len(b)/2:]); err != nil {
		return b == nil, 0
	}
	return b == nil, total(b)
}

func ReadRest(data, b []byte) (bool, bool) {
	r := bytes.NewReader(data)
	rest, err := io.ReadAll(r)
	copy(b, rest)
	return rest == nil || err != nil, b == nil
}

type leaf struct {
	Body []byte
	Used int
}

func (p *leaf) put(v byte) {
	if p.Used < len(p.Body) && p.Used >= 0 {
		p.Body[p.Used] = v
		p.Used++
	}
}

func Page(b []byte) (bool, bool, int) {
	p := leaf{Body: b}
	p.put(4)
	p.put(5)
	return p.Body == nil, b == nil, p.Used
}

func (p *leaf) add(more []byte) { p.Body = append(p.Body, more...) }

func PageGrows(b, more []byte) (bool, int) {
	p := leaf{Body: slices.Clone(b)}
	p.add(more)
	p.put(5)
	return p.Body == nil, len(p.Body)
}

func Table(b []byte) (bool, uint16) {
	if len(b) >= 2 {
		binary.BigEndian.PutUint16(b, 700)
		return b == nil, binary.BigEndian.Uint16(b)
	}
	return b == nil, 0
}

func total(b []byte) int {
	n := 0
	for _, c := range b {
		n = 2*n + int(c)
	}
	return n
}
