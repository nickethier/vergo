// Package offsets writes into a list that a rule gets, at an offset.
package offsets

import (
	"encoding/binary"
	"errors"
)

var errShort = errors.New("short")

type problem struct{ text string }

func (p *problem) Error() string { return p.text }

func put(b []byte, off int, v uint16) (int, error) {
	if off < 0 || off+2 > len(b) {
		return len(b), &problem{"short"}
	}
	binary.BigEndian.PutUint16(b[off:], v)
	return off + 2, nil
}

func set(b []byte, i int, x byte) { b[i] = x }

func shift(dst, src []byte) {
	for i := range dst {
		if i < len(src) {
			dst[i] = src[i] + 1
		}
	}
}

func sum(b []byte) (n int) {
	for i, x := range b {
		n = n*31 + int(x) + i
	}
	return n
}

type msg struct {
	body []byte
	n    int
}

func (m *msg) put(x byte) {
	if m.n < len(m.body) {
		m.body[m.n] = x
		m.n++
	}
}

func Put(b []byte, off int, v uint16) int {
	end, err := put(b, off, v)
	if err != nil {
		return -end
	}
	return sum(b) + end
}

// Past writes past the end of b, which panics.
func Past(b []byte, off int, v uint16) int {
	binary.BigEndian.PutUint16(b[off:], v)
	return sum(b)
}

func Little(b []byte, off int, v uint32) int {
	binary.LittleEndian.PutUint32(b[off:], v)
	return sum(b)
}

func Set(b []byte, i int, x byte) int { set(b, i, x); return sum(b) }

func SetPart(b []byte, lo, hi, i int, x byte) int { set(b[lo:hi], i, x); return sum(b) }

func Direct(b []byte, i int, x byte) int { b[i] = x; return sum(b) }

func DirectTwice(b []byte, i, j int) int { b[i] = 1; b[j] += 2; return sum(b) }

func Old(b []byte, i int) int {
	old := b[i]
	set(b, i, old+1)
	return int(old)*1000 + sum(b)
}

// Name keeps a second name of a part of b.
func Name(b []byte, i int) int {
	c := b[1:]
	set(b, i, 9)
	return sum(c)
}

func NameBefore(b []byte, i int) int {
	c := b[1:]
	set(c, i, 9)
	return sum(b)
}

func Overlap(b []byte, i int) int { shift(b[i:], b); return sum(b) }

func OverlapBack(b []byte, i int) int { shift(b, b[i:]); return sum(b) }

func CopyOver(b []byte, i int) int { n := copy(b[i:], b); return sum(b) + n }

func CopyBack(b []byte, i int) int { n := copy(b, b[i:]); return sum(b) + n }

func CopyText(b []byte, i int, s string) int { n := copy(b[i:], s); return sum(b) + n }

func Two(a, b []byte, i int) int { set(a, i, 5); return sum(a)*7 + sum(b) }

func TwoWrites(a, b []byte, i int) int { set(a, i, 5); set(b, i, 6); return sum(a)*7 + sum(b) }

func Other(a []byte, b []uint16, i int) int { set(a, i, 5); b[i] = 3; return sum(a)*7 + int(b[0]) }

func Nested(a []byte, b [][]byte, i int) int {
	set(a, i, 5)
	if len(b) == 0 {
		return 0
	}
	return sum(b[0])
}

func Arrays(a []byte, b [][2]byte, i int) int {
	set(a, i, 5)
	if len(b) == 0 {
		return 0
	}
	return int(b[0][1])
}

func Pointer(a []byte, p *byte, i int) int {
	if p == nil {
		return 0
	}
	set(a, i, 5)
	return int(*p)
}

func Any(a []byte, x any, i int) int {
	set(a, i, 5)
	if b, ok := x.([]byte); ok {
		return sum(b)
	}
	return 0
}

func Text(a []byte, s string, i int) int { set(a, i, 5); return sum([]byte(s)) + sum(a) }

func Grown(b []byte, i int) int {
	c := append(b, 1)
	set(b, i, 9)
	return sum(c)
}

func GrownWrite(b []byte, i int) int {
	c := append(b, 1)
	set(c, i, 9)
	return sum(b)
}

func Loop(b []byte, n int) int {
	off := 0
	for i := range n & 7 {
		end, err := put(b, off, uint16(i*300))
		if err != nil {
			return -off
		}
		off = end
	}
	return sum(b)
}

func Fill(b []byte, x byte) int {
	for i := range b {
		b[i] = x + byte(i)
	}
	return sum(b)
}

func FillWhile(b []byte) int {
	for i, x := range b {
		if i+1 < len(b) {
			b[i+1] = x + 1
		}
	}
	return sum(b)
}

func Nil(b []byte, i int) int {
	if i >= 0 && i < len(b) {
		b[i] = 1
	}
	if b == nil {
		return -1
	}
	return sum(b)
}

func NilCall(b []byte, i int) int {
	if i >= 0 && i < len(b) {
		set(b, i, 1)
	}
	if b == nil {
		return -1
	}
	return sum(b)
}

func NilFirst(b []byte, i int) int {
	if b == nil {
		return -1
	}
	set(b, i, 1)
	return sum(b)
}

func isNil(b []byte, i int) bool {
	if i >= 0 && i < len(b) {
		b[i] = 1
	}
	return b == nil
}

func NilInside(b []byte, i int) bool { return isNil(b, i) }

func Struct(b []byte, x, y byte) int {
	m := msg{body: b}
	m.put(x)
	m.put(y)
	return sum(b) + m.n
}

func Cut(b []byte, i int) int {
	b = b[i:]
	set(b, 0, 7)
	return sum(b)
}

func Half(b []byte, i int) int {
	x, y := b[:i], b[i:]
	set(x, 0, 7)
	set(y, 0, 8)
	return sum(x)*3 + sum(y)
}

func HalfRoom(b []byte, i int) int {
	x := append(b[:i], 77)
	return sum(x)*3 + sum(b)
}

func Branch(b []byte, i int, first bool) int {
	if first {
		set(b, i, 7)
	} else {
		b[0]++
	}
	return sum(b)
}

func Order(b []byte, i int) int { return int(b[0])*100 + change(b, i) }

func change(b []byte, i int) int { b[i] = 50; return int(b[i]) }

func Later(b []byte, i int) (n int) {
	defer func() { n += sum(b) }()
	set(b, i, 3)
	return 1
}

func Kept(b []byte, i int) int {
	s := string(b)
	set(b, i, 3)
	return sum([]byte(s))
}

func Variadic(i int, b ...byte) int { set(b, i, 3); return sum(b) }

func Words(b []uint32, i int, v uint32) uint32 { b[i] = v; b[i] ^= 5; return b[i] + b[0] }

type item struct {
	n    int
	tags []item
}

func Items(b []item, i int) int {
	b[i].n = 4
	if len(b[0].tags) != 0 {
		return b[0].tags[0].n
	}
	return b[0].n
}

func Names(b []string, i int, s string) int { b[i] = s; return len(b[0]) }
