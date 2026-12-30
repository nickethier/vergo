// Package branches has functions with many branches in a row. The model of such
// a function would repeat its rest after each of them.
package branches

import (
	"errors"
	"slices"
)

var errOdd = errors.New("odd")

// Types reads the types in a bit map, as a DNS library does.
func Types(msg []byte) ([]uint16, bool) {
	var out []uint16
	last := -1
	off := 0
	for off < len(msg) {
		if off+2 > len(msg) {
			return out, false
		}
		window, length := int(msg[off]), int(msg[off+1])
		off += 2
		if window <= last || length == 0 || off+length > len(msg) {
			return out, false
		}
		for j, b := range msg[off : off+length] {
			if b&0x80 == 0x80 {
				out = append(out, uint16(window*256+j*8+0))
			}
			if b&0x40 == 0x40 {
				out = append(out, uint16(window*256+j*8+1))
			}
			if b&0x20 == 0x20 {
				out = append(out, uint16(window*256+j*8+2))
			}
			if b&0x10 == 0x10 {
				out = append(out, uint16(window*256+j*8+3))
			}
			if b&0x8 == 0x8 {
				out = append(out, uint16(window*256+j*8+4))
			}
			if b&0x4 == 0x4 {
				out = append(out, uint16(window*256+j*8+5))
			}
			if b&0x2 == 0x2 {
				out = append(out, uint16(window*256+j*8+6))
			}
			if b&0x1 == 0x1 {
				out = append(out, uint16(window*256+j*8+7))
			}
			if b == 0xff {
				out = append(out, 0xffff)
			}
			if b == 0xf0 {
				out = append(out, 0xfff0)
			}
			if b == 0x0f {
				out = append(out, 0xff0f)
			}
		}
		off += length
		last = window
	}
	return out, true
}

func Line(x int) []int {
	var out []int
	if x>>0&1 != 0 {
		out = append(out, x+0)
	}
	if x>>1&1 != 0 {
		out = append(out, x+1)
	}
	if x>>2&1 != 0 {
		out = append(out, x+2)
	}
	if x>>3&1 != 0 {
		out = append(out, x+3)
	}
	if x>>4&1 != 0 {
		out = append(out, x+4)
	}
	if x>>5&1 != 0 {
		out = append(out, x+5)
	}
	if x>>6&1 != 0 {
		out = append(out, x+6)
	}
	if x>>7&1 != 0 {
		out = append(out, x+7)
	}
	if x>>8&1 != 0 {
		out = append(out, x+8)
	}
	if x>>9&1 != 0 {
		out = append(out, x+9)
	}
	if x>>10&1 != 0 {
		out = append(out, x+10)
	}
	if x>>11&1 != 0 {
		out = append(out, x+11)
	}
	return out
}

// Two variables, and a condition that reads what an earlier branch assigned.
func Two(x, y int) ([]int, int) {
	n := 0
	out := []int{y}
	if (x+n)>>0&1 != 0 {
		out = append(out, n)
		n += 0 + y
	}
	if (x+n)>>1&1 != 0 {
		out = append(out, n)
		n += 1 + y
	}
	if (x+n)>>2&1 != 0 {
		out = append(out, n)
		n += 2 + y
	}
	if (x+n)>>3&1 != 0 {
		out = append(out, n)
		n += 3 + y
	}
	if (x+n)>>4&1 != 0 {
		out = append(out, n)
		n += 4 + y
	}
	if (x+n)>>5&1 != 0 {
		out = append(out, n)
		n += 5 + y
	}
	if (x+n)>>6&1 != 0 {
		out = append(out, n)
		n += 6 + y
	}
	if (x+n)>>7&1 != 0 {
		out = append(out, n)
		n += 7 + y
	}
	if (x+n)>>8&1 != 0 {
		out = append(out, n)
		n += 8 + y
	}
	if (x+n)>>9&1 != 0 {
		out = append(out, n)
		n += 9 + y
	}
	if (x+n)>>10&1 != 0 {
		out = append(out, n)
		n += 10 + y
	}
	if (x+n)>>11&1 != 0 {
		out = append(out, n)
		n += 11 + y
	}
	return out, n + len(out)
}

func Scalars(x, y int) (int, int, bool) {
	a, b, c := x, y, false
	if a>>0&1 == 0 {
		a, b = b, a+0
	}
	if a>>1&1 == 1 {
		c = !c
		a -= b
	}
	if a>>2&1 == 0 {
		b ^= a
	}
	if a>>3&1 == 1 {
		a, b = b, a+3
	}
	if a>>4&1 == 0 {
		c = !c
		a -= b
	}
	if a>>5&1 == 1 {
		b ^= a
	}
	if a>>6&1 == 0 {
		a, b = b, a+6
	}
	if a>>7&1 == 1 {
		c = !c
		a -= b
	}
	if a>>8&1 == 0 {
		b ^= a
	}
	if a>>9&1 == 1 {
		a, b = b, a+9
	}
	if a>>10&1 == 0 {
		c = !c
		a -= b
	}
	if a>>11&1 == 1 {
		b ^= a
	}
	return a, b, c
}

func Returns(x, y int) (int, error) {
	n := y
	if x>>0&1 != 0 {
		n += 0
	}
	if x>>1&1 != 0 {
		n += 1
	}
	if x>>2&1 != 0 {
		if n > 10 {
			return n, errOdd
		}
		n *= 3
	}
	if x>>3&1 != 0 {
		n += 3
	}
	if x>>4&1 != 0 {
		n += 4
	}
	if x>>5&1 != 0 {
		n += 5
	}
	if x>>6&1 != 0 {
		if n > 30 {
			return n, errOdd
		}
		n *= 3
	}
	if x>>7&1 != 0 {
		n += 7
	}
	if x>>8&1 != 0 {
		n += 8
	}
	if x>>9&1 != 0 {
		n += 9
	}
	if x>>10&1 != 0 {
		if n > 50 {
			return n, errOdd
		}
		n *= 3
	}
	if x>>11&1 != 0 {
		n += 11
	}
	if n&1 == 1 {
		return 0, errOdd
	}
	return n, nil
}

func InLoop(xs []int, y int) (int, int) {
	n, m := 0, y
	for i, x := range xs {
		if x>>0&1 != 0 {
			n += i + 0
		}
		if x>>1&1 != 0 {
			m, n = n, m+1
		}
		if x>>2&1 != 0 {
			m += n
		}
		if x>>3&1 != 0 {
			if m == 3 {
				continue
			}
			m += x
		}
		if x>>4&1 != 0 {
			n += i + 4
		}
		if x>>5&1 != 0 {
			m, n = n, m+1
		}
		if x>>6&1 != 0 {
			m += n
		}
		if x>>7&1 != 0 {
			if m == 7 {
				continue
			}
			m += x
		}
		if x>>8&1 != 0 {
			n += i + 8
		}
		if x>>9&1 != 0 {
			m, n = n, m+1
		}
		if x>>10&1 != 0 {
			m += n
		}
		if x>>11&1 != 0 {
			if m == 11 {
				continue
			}
			m += x
		}
	}
	return n, m
}

func Breaks(xs []int, y int) (int, int) {
	n, m := 0, y
outer:
	for i, x := range xs {
		for j := range 3 {
			if (x+j)>>0&1 != 0 {
				n += i + 0
			}
			if (x+j)>>1&1 != 0 {
				if n > 40 {
					continue outer
				}
				m++
			}
			if (x+j)>>2&1 != 0 {
				if m == 2 {
					break outer
				}
				m += x
			}
			if (x+j)>>3&1 != 0 {
				if n == 6 {
					return n, -1
				}
				n--
			}
			if (x+j)>>4&1 != 0 {
				n += i + 4
			}
			if (x+j)>>5&1 != 0 {
				if n > 40 {
					continue outer
				}
				m++
			}
			if (x+j)>>6&1 != 0 {
				if m == 6 {
					break outer
				}
				m += x
			}
			if (x+j)>>7&1 != 0 {
				if n == 14 {
					return n, -1
				}
				n--
			}
			if (x+j)>>8&1 != 0 {
				n += i + 8
			}
			if (x+j)>>9&1 != 0 {
				if n > 40 {
					continue outer
				}
				m++
			}
			if (x+j)>>10&1 != 0 {
				if m == 10 {
					break outer
				}
				m += x
			}
			if (x+j)>>11&1 != 0 {
				if n == 22 {
					return n, -1
				}
				n--
			}
		}
	}
	return n, m
}

func Switches(x, y int) string {
	s := ""
	switch (x >> 0) & 3 {
	case 0:
		s += "a"
	case 1:
		y += 0
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "0" + s
	}
	switch (x >> 2) & 3 {
	case 0:
		s += "b"
	case 1:
		y += 1
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "1" + s
	}
	switch (x >> 4) & 3 {
	case 0:
		s += "c"
	case 1:
		y += 2
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "2" + s
	}
	switch (x >> 6) & 3 {
	case 0:
		s += "d"
	case 1:
		y += 3
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "3" + s
	}
	switch (x >> 8) & 3 {
	case 0:
		s += "e"
	case 1:
		y += 4
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "4" + s
	}
	switch (x >> 10) & 3 {
	case 0:
		s += "f"
	case 1:
		y += 5
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "5" + s
	}
	switch (x >> 12) & 3 {
	case 0:
		s += "g"
	case 1:
		y += 6
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "6" + s
	}
	switch (x >> 14) & 3 {
	case 0:
		s += "h"
	case 1:
		y += 7
		fallthrough
	case 2:
		if y > 20 {
			break
		}
		s = "7" + s
	}
	return s
}

func ElseIfs(x, y int) (n int) {
	if x>>0&1 != 0 {
		n += y
	} else if n > 0 {
		n -= 0
	} else {
		y++
	}
	if x>>1&1 != 0 {
		n += y
	} else if n > 2 {
		n -= 1
	} else {
		y++
	}
	if x>>2&1 != 0 {
		n += y
	} else if n > 4 {
		n -= 2
	} else {
		y++
	}
	if x>>3&1 != 0 {
		n += y
	} else if n > 6 {
		n -= 3
	} else {
		y++
	}
	if x>>4&1 != 0 {
		n += y
	} else if n > 8 {
		n -= 4
	} else {
		y++
	}
	if x>>5&1 != 0 {
		n += y
	} else if n > 10 {
		n -= 5
	} else {
		y++
	}
	if x>>6&1 != 0 {
		n += y
	} else if n > 12 {
		n -= 6
	} else {
		y++
	}
	if x>>7&1 != 0 {
		n += y
	} else if n > 14 {
		n -= 7
	} else {
		y++
	}
	if x>>8&1 != 0 {
		n += y
	} else if n > 16 {
		n -= 8
	} else {
		y++
	}
	if x>>9&1 != 0 {
		n += y
	} else if n > 18 {
		n -= 9
	} else {
		y++
	}
	return n + y
}

func NamedResult(x, y int) (n int, ok bool) {
	if x>>0&1 != 0 {
		n += y
		ok = n > 0
	}
	if x>>1&1 != 0 {
		n += y
		ok = n > 1
	}
	if x>>2&1 != 0 {
		n += y
		ok = n > 2
	}
	if x>>3&1 != 0 {
		n += y
		ok = n > 3
	}
	if x>>4&1 != 0 {
		n += y
		ok = n > 4
	}
	if x>>5&1 != 0 {
		n += y
		ok = n > 5
	}
	if x>>6&1 != 0 {
		n += y
		ok = n > 6
	}
	if x>>7&1 != 0 {
		n += y
		ok = n > 7
	}
	if x>>8&1 != 0 {
		n += y
		ok = n > 8
	}
	if x>>9&1 != 0 {
		n += y
		ok = n > 9
	}
	if x>>10&1 != 0 {
		n += y
		ok = n > 10
	}
	if x>>11&1 != 0 {
		n += y
		ok = n > 11
	}
	return
}

// Every branch panics for some input.
func Index(xs []int, x int) int {
	n := 0
	if x>>0&1 != 0 {
		n += xs[0%3]
	}
	if x>>1&1 != 0 {
		n += xs[1%3]
	}
	if x>>2&1 != 0 {
		n += xs[2%3]
	}
	if x>>3&1 != 0 {
		n += xs[3%3]
	}
	if x>>4&1 != 0 {
		n += xs[4%3]
	}
	if x>>5&1 != 0 {
		n += xs[5%3]
	}
	if x>>6&1 != 0 {
		n += xs[6%3]
	}
	if x>>7&1 != 0 {
		n += xs[7%3]
	}
	if x>>8&1 != 0 {
		n += xs[8%3]
	}
	if x>>9&1 != 0 {
		n += xs[9%3]
	}
	if x>>10&1 != 0 {
		n += xs[10%3]
	}
	if x>>11&1 != 0 {
		n += xs[11%3]
	}
	return n
}

func Short(xs []int, x int) int {
	n := 1
	if x>>0&1 != 0 && len(xs) > 0 && xs[0] > n {
		n += 0 * n
	}
	if x>>1&1 != 0 && len(xs) > 1 && xs[1] > n {
		n += 1 * n
	}
	if x>>2&1 != 0 && len(xs) > 2 && xs[2] > n {
		n += 2 * n
	}
	if x>>3&1 != 0 && len(xs) > 3 && xs[3] > n {
		n += 3 * n
	}
	if x>>4&1 != 0 && len(xs) > 0 && xs[0] > n {
		n += 4 * n
	}
	if x>>5&1 != 0 && len(xs) > 1 && xs[1] > n {
		n += 5 * n
	}
	if x>>6&1 != 0 && len(xs) > 2 && xs[2] > n {
		n += 6 * n
	}
	if x>>7&1 != 0 && len(xs) > 3 && xs[3] > n {
		n += 7 * n
	}
	if x>>8&1 != 0 && len(xs) > 0 && xs[0] > n {
		n += 8 * n
	}
	if x>>9&1 != 0 && len(xs) > 1 && xs[1] > n {
		n += 9 * n
	}
	if x>>10&1 != 0 && len(xs) > 2 && xs[2] > n {
		n += 10 * n
	}
	if x>>11&1 != 0 && len(xs) > 3 && xs[3] > n {
		n += 11 * n
	}
	return n
}

// The code has a variable of its own between the branches.
func Locals(x, y int) int {
	n := y
	z0 := n + 0
	if x>>0&1 != 0 {
		n = z0 * 2
	}
	z1 := n + 1
	if x>>1&1 != 0 {
		n = z1 * 2
	}
	z2 := n + 2
	if x>>2&1 != 0 {
		n = z2 * 2
	}
	z3 := n + 3
	if x>>3&1 != 0 {
		n = z3 * 2
	}
	z4 := n + 4
	if x>>4&1 != 0 {
		n = z4 * 2
	}
	z5 := n + 5
	if x>>5&1 != 0 {
		n = z5 * 2
	}
	z6 := n + 6
	if x>>6&1 != 0 {
		n = z6 * 2
	}
	z7 := n + 7
	if x>>7&1 != 0 {
		n = z7 * 2
	}
	z8 := n + 8
	if x>>8&1 != 0 {
		n = z8 * 2
	}
	z9 := n + 9
	if x>>9&1 != 0 {
		n = z9 * 2
	}
	z10 := n + 10
	if x>>10&1 != 0 {
		n = z10 * 2
	}
	z11 := n + 11
	if x>>11&1 != 0 {
		n = z11 * 2
	}
	return n + z0
}

type state struct {
	a, b int
	tags []string
}

func Struct(x int, s state) state {
	if x>>0&1 != 0 {
		s.a += 0
	}
	if x>>1&1 != 0 {
		s.b = s.a
	}
	if x>>2&1 != 0 {
		s.tags = append(s.tags, "2")
	}
	if x>>3&1 != 0 {
		s.a += 3
	}
	if x>>4&1 != 0 {
		s.b = s.a
	}
	if x>>5&1 != 0 {
		s.tags = append(s.tags, "5")
	}
	if x>>6&1 != 0 {
		s.a += 6
	}
	if x>>7&1 != 0 {
		s.b = s.a
	}
	if x>>8&1 != 0 {
		s.tags = append(s.tags, "8")
	}
	if x>>9&1 != 0 {
		s.a += 9
	}
	if x>>10&1 != 0 {
		s.b = s.a
	}
	if x>>11&1 != 0 {
		s.tags = append(s.tags, "11")
	}
	return s
}

func StructValue(x int, s state) state {
	t := s
	if x>>0&1 != 0 {
		t = state{t.b, t.a + 0, t.tags}
	}
	if x>>1&1 != 0 {
		s = t
	}
	if x>>2&1 != 0 {
		t = s
	}
	if x>>3&1 != 0 {
		t = state{t.b, t.a + 3, t.tags}
	}
	if x>>4&1 != 0 {
		s = t
	}
	if x>>5&1 != 0 {
		t = s
	}
	if x>>6&1 != 0 {
		t = state{t.b, t.a + 6, t.tags}
	}
	if x>>7&1 != 0 {
		s = t
	}
	if x>>8&1 != 0 {
		t = s
	}
	if x>>9&1 != 0 {
		t = state{t.b, t.a + 9, t.tags}
	}
	if x>>10&1 != 0 {
		s = t
	}
	if x>>11&1 != 0 {
		t = s
	}
	t.a -= s.b
	return t
}

func (s *state) bump(x int) {
	if x>>0&1 != 0 {
		s.a += 0
	}
	if x>>1&1 != 0 {
		s.b = s.a
	}
	if x>>2&1 != 0 {
		s.a += 2
	}
	if x>>3&1 != 0 {
		s.b = s.a
	}
	if x>>4&1 != 0 {
		s.a += 4
	}
	if x>>5&1 != 0 {
		s.b = s.a
	}
	if x>>6&1 != 0 {
		s.a += 6
	}
	if x>>7&1 != 0 {
		s.b = s.a
	}
	if x>>8&1 != 0 {
		s.a += 8
	}
	if x>>9&1 != 0 {
		s.b = s.a
	}
	if x>>10&1 != 0 {
		s.a += 10
	}
	if x>>11&1 != 0 {
		s.b = s.a
	}
}
func Method(x int, s state) (int, int) {
	s.bump(x)
	return s.a, s.b
}

func Loops(xs []int, x int) int {
	n := 0
	if x>>0&1 != 0 {
		for _, y := range xs {
			n += y * 1
		}
	}
	if x>>1&1 != 0 {
		n ^= 1
	}
	if x>>2&1 != 0 {
		n ^= 2
	}
	if x>>3&1 != 0 {
		n ^= 3
	}
	if x>>4&1 != 0 {
		n ^= 4
	}
	if x>>5&1 != 0 {
		for _, y := range xs {
			n += y * 6
		}
	}
	if x>>6&1 != 0 {
		n ^= 6
	}
	if x>>7&1 != 0 {
		n ^= 7
	}
	if x>>8&1 != 0 {
		n ^= 8
	}
	if x>>9&1 != 0 {
		n ^= 9
	}
	if x>>10&1 != 0 {
		n ^= 10
	}
	if x>>11&1 != 0 {
		n ^= 11
	}
	if x>>12&1 != 0 {
		n ^= 12
	}
	if x>>13&1 != 0 {
		n ^= 13
	}
	return n
}

// The filter writes over its input while the loop reads it.
func Filter(in []int, x int) []int {
	xs := slices.Clone(in)
	out := xs[:0]
	for _, y := range xs {
		if y>>0&1 != 0 {
			x += 0
		}
		if y>>1&1 != 0 {
			x += 1
		}
		if y>>2&1 != 0 {
			x += 2
		}
		if y>>3&1 != 0 {
			x += 3
		}
		if y>>4&1 != 0 {
			x += 4
		}
		if y>>5&1 != 0 {
			x += 5
		}
		if y>>6&1 != 0 {
			x += 6
		}
		if y>>7&1 != 0 {
			x += 7
		}
		if y>>8&1 != 0 {
			x += 8
		}
		if y>>9&1 != 0 {
			x += 9
		}
		if y>>10&1 != 0 {
			x += 10
		}
		if y>>11&1 != 0 {
			x += 11
		}
		if x&1 == 0 {
			out = append(out, y)
		}
	}
	return out
}

func FilterTwice(in []int, x int) ([]int, int) {
	xs := slices.Clone(in)
	out := xs[:0]
	if x>>0&1 != 0 {
		out = append(out, x+0)
	}
	if x>>1&1 != 0 {
		out = append(out, x+1)
	}
	if x>>2&1 != 0 {
		out = append(out, x+2)
	}
	if x>>3&1 != 0 {
		out = append(out, x+3)
	}
	if x>>4&1 != 0 {
		out = append(out, x+4)
	}
	if x>>5&1 != 0 {
		out = append(out, x+5)
	}
	if x>>6&1 != 0 {
		out = append(out, x+6)
	}
	if x>>7&1 != 0 {
		out = append(out, x+7)
	}
	if x>>8&1 != 0 {
		out = append(out, x+8)
	}
	if x>>9&1 != 0 {
		out = append(out, x+9)
	}
	if x>>10&1 != 0 {
		out = append(out, x+10)
	}
	if x>>11&1 != 0 {
		out = append(out, x+11)
	}
	n := 0
	for _, y := range xs {
		n = n*3 + y
	}
	return out, n
}

// Both lists can share the place behind the last element of base.
func SharedRoom(x int) ([]int, []int) {
	base := append(make([]int, 0, 8), 1, 2)
	a, b := base, base
	if x>>0&1 != 0 {
		b = append(base, 0)
	}
	if x>>1&1 != 0 {
		a = append(base, 1)
	}
	if x>>2&1 != 0 {
		b = append(base, 20)
	}
	if x>>3&1 != 0 {
		a = append(base, 3)
	}
	if x>>4&1 != 0 {
		b = append(base, 40)
	}
	if x>>5&1 != 0 {
		a = append(base, 5)
	}
	if x>>6&1 != 0 {
		b = append(base, 60)
	}
	if x>>7&1 != 0 {
		a = append(base, 7)
	}
	if x>>8&1 != 0 {
		b = append(base, 80)
	}
	if x>>9&1 != 0 {
		a = append(base, 9)
	}
	if x>>10&1 != 0 {
		b = append(base, 100)
	}
	if x>>11&1 != 0 {
		a = append(base, 11)
	}
	return a, b
}

func SharedInput(xs []int, x int) ([]int, []int) {
	a := xs
	if x>>0&1 != 0 {
		a = append(a, 0)
	}
	if x>>1&1 != 0 {
		a = append(a, 1)
	}
	if x>>2&1 != 0 {
		a = append(a, 2)
	}
	if x>>3&1 != 0 {
		a = append(a, 3)
	}
	if x>>4&1 != 0 {
		a = append(a, 4)
	}
	if x>>5&1 != 0 {
		a = append(a, 5)
	}
	if x>>6&1 != 0 {
		a = append(a, 6)
	}
	if x>>7&1 != 0 {
		a = append(a, 7)
	}
	if x>>8&1 != 0 {
		a = append(a, 8)
	}
	if x>>9&1 != 0 {
		a = append(a, 9)
	}
	if x>>10&1 != 0 {
		a = append(a, 10)
	}
	if x>>11&1 != 0 {
		a = append(a, 11)
	}
	xs = append(xs, 99)
	return a, xs
}

func Stores(in []int, x int) []int {
	xs := slices.Clone(in)
	if x>>0&1 != 0 && len(xs) > 0 {
		xs[0] += 0
	}
	if x>>1&1 != 0 && len(xs) > 1 {
		xs[1] += 1
	}
	if x>>2&1 != 0 && len(xs) > 2 {
		xs[2] += 2
	}
	if x>>3&1 != 0 && len(xs) > 0 {
		xs[0] += 3
	}
	if x>>4&1 != 0 && len(xs) > 1 {
		xs[1] += 4
	}
	if x>>5&1 != 0 && len(xs) > 2 {
		xs[2] += 5
	}
	if x>>6&1 != 0 && len(xs) > 0 {
		xs[0] += 6
	}
	if x>>7&1 != 0 && len(xs) > 1 {
		xs[1] += 7
	}
	if x>>8&1 != 0 && len(xs) > 2 {
		xs[2] += 8
	}
	if x>>9&1 != 0 && len(xs) > 0 {
		xs[0] += 9
	}
	if x>>10&1 != 0 && len(xs) > 1 {
		xs[1] += 10
	}
	if x>>11&1 != 0 && len(xs) > 2 {
		xs[2] += 11
	}
	return xs
}

func StoresAlias(in []int, x int) (int, []int) {
	xs := slices.Clone(in)
	ys := xs
	if x>>0&1 != 0 && len(xs) > 0 {
		ys = append(ys, 0)
	}
	if x>>1&1 != 0 && len(xs) > 1 {
		xs[1] += 1
	}
	if x>>2&1 != 0 && len(xs) > 2 {
		ys = append(ys, 2)
	}
	if x>>3&1 != 0 && len(xs) > 0 {
		xs[0] += 3
	}
	if x>>4&1 != 0 && len(xs) > 1 {
		ys = append(ys, 4)
	}
	if x>>5&1 != 0 && len(xs) > 2 {
		xs[2] += 5
	}
	if x>>6&1 != 0 && len(xs) > 0 {
		ys = append(ys, 6)
	}
	if x>>7&1 != 0 && len(xs) > 1 {
		xs[1] += 7
	}
	if x>>8&1 != 0 && len(xs) > 2 {
		ys = append(ys, 8)
	}
	if x>>9&1 != 0 && len(xs) > 0 {
		xs[0] += 9
	}
	if x>>10&1 != 0 && len(xs) > 1 {
		ys = append(ys, 10)
	}
	if x>>11&1 != 0 && len(xs) > 2 {
		xs[2] += 11
	}
	n := 0
	for _, y := range ys {
		n += y
	}
	return n, xs
}

func Maps(x int) (int, int) {
	m := map[int]int{}
	if x>>0&1 != 0 {
		m[0] += 0
	}
	if x>>1&1 != 0 {
		m[1] += 1
	}
	if x>>2&1 != 0 {
		m[2] += 2
	}
	if x>>3&1 != 0 {
		m[3] += 3
	}
	if x>>4&1 != 0 {
		m[0] += 4
	}
	if x>>5&1 != 0 {
		m[1] += 5
	}
	if x>>6&1 != 0 {
		m[2] += 6
	}
	if x>>7&1 != 0 {
		m[3] += 7
	}
	if x>>8&1 != 0 {
		m[0] += 8
	}
	if x>>9&1 != 0 {
		m[1] += 9
	}
	if x>>10&1 != 0 {
		m[2] += 10
	}
	if x>>11&1 != 0 {
		m[3] += 11
	}
	return m[1], len(m)
}

func Closure(x int) (int, int) {
	n, calls := 0, 0
	add := func(k int) { calls++; n += k * calls }
	if x>>0&1 != 0 {
		add(0)
	}
	if x>>1&1 != 0 {
		add(1)
	}
	if x>>2&1 != 0 {
		add(2)
	}
	if x>>3&1 != 0 {
		add(3)
	}
	if x>>4&1 != 0 {
		add(4)
	}
	if x>>5&1 != 0 {
		add(5)
	}
	if x>>6&1 != 0 {
		add(6)
	}
	if x>>7&1 != 0 {
		add(7)
	}
	if x>>8&1 != 0 {
		add(8)
	}
	if x>>9&1 != 0 {
		add(9)
	}
	if x>>10&1 != 0 {
		add(10)
	}
	if x>>11&1 != 0 {
		add(11)
	}
	return n, calls
}

func Deferred(x int) (n int) {
	defer func() { n *= 2 }()
	if x>>0&1 != 0 {
		n += 0
	}
	if x>>1&1 != 0 {
		n += 1
	}
	if x>>2&1 != 0 {
		n += 2
	}
	if x>>3&1 != 0 {
		n += 3
	}
	if x>>4&1 != 0 {
		n += 4
	}
	if x>>5&1 != 0 {
		n += 5
	}
	if x>>6&1 != 0 {
		n += 6
	}
	if x>>7&1 != 0 {
		n += 7
	}
	if x>>8&1 != 0 {
		n += 8
	}
	if x>>9&1 != 0 {
		n += 9
	}
	if x>>10&1 != 0 {
		n += 10
	}
	if x>>11&1 != 0 {
		n += 11
	}
	return n + 1
}

func helper(x, k int) (int, error) {
	if x>>k&1 != 0 {
		return k, errOdd
	}
	return x + k, nil
}
func Errors(x int) (int, bool) {
	n := 0
	var err error
	if m, e := helper(x, 0); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 1); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 2); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 3); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 4); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 5); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 6); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 7); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 8); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 9); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 10); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 11); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 12); e != nil {
		err = e
	} else {
		n += m
	}
	if m, e := helper(x, 13); e != nil {
		err = e
	} else {
		n += m
	}
	return n, err != nil
}

func Goto(x int) int {
	n := 0
	if x>>0&1 != 0 {
		n += 0
	}
	if x>>1&1 != 0 {
		n += 1
	}
	if x>>2&1 != 0 {
		n += 2
	}
	if x>>3&1 != 0 {
		n += 3
	}
	if x>>4&1 != 0 {
		n += 4
	}
	if x>>5&1 != 0 {
		n++
		goto done
	}
	if x>>6&1 != 0 {
		n += 6
	}
	if x>>7&1 != 0 {
		n += 7
	}
	if x>>8&1 != 0 {
		n += 8
	}
	if x>>9&1 != 0 {
		n += 9
	}
	if x>>10&1 != 0 {
		n += 10
	}
	if x>>11&1 != 0 {
		n += 11
	}
	n *= 2
done:
	return n
}

func Literal(x, y int) int {
	f := func(z int) int {
		n := z
		if x>>0&1 != 0 {
			n += 0 * n
		}
		if x>>1&1 != 0 {
			n += 1 * n
		}
		if x>>2&1 != 0 {
			n += 2 * n
		}
		if x>>3&1 != 0 {
			n += 3 * n
		}
		if x>>4&1 != 0 {
			n += 4 * n
		}
		if x>>5&1 != 0 {
			n += 5 * n
		}
		if x>>6&1 != 0 {
			n += 6 * n
		}
		if x>>7&1 != 0 {
			n += 7 * n
		}
		if x>>8&1 != 0 {
			n += 8 * n
		}
		if x>>9&1 != 0 {
			n += 9 * n
		}
		if x>>10&1 != 0 {
			n += 10 * n
		}
		if x>>11&1 != 0 {
			n += 11 * n
		}
		return n
	}
	return f(y) - f(1)
}

func Generic(x int, a, b string) string { return pick(x, a, b) }
func pick[T any](x int, a, b T) T {
	if x>>0&1 != 0 {
		a = b
	}
	if x>>1&1 != 0 {
		a, b = b, a
	}
	if x>>2&1 != 0 {
		a = b
	}
	if x>>3&1 != 0 {
		a, b = b, a
	}
	if x>>4&1 != 0 {
		a = b
	}
	if x>>5&1 != 0 {
		a, b = b, a
	}
	if x>>6&1 != 0 {
		a = b
	}
	if x>>7&1 != 0 {
		a, b = b, a
	}
	if x>>8&1 != 0 {
		a = b
	}
	if x>>9&1 != 0 {
		a, b = b, a
	}
	if x>>10&1 != 0 {
		a = b
	}
	if x>>11&1 != 0 {
		a, b = b, a
	}
	return a
}

func Bytes(s string, x int) string {
	b := []byte(s)
	if x>>0&1 != 0 {
		b = append(b, byte('a'+0))
	}
	if x>>1&1 != 0 {
		b = append(b, byte('a'+1))
	}
	if x>>2&1 != 0 {
		b = append(b, byte('a'+2))
	}
	if x>>3&1 != 0 {
		b = append(b, byte('a'+3))
	}
	if x>>4&1 != 0 {
		b = append(b, byte('a'+4))
	}
	if x>>5&1 != 0 {
		b = append(b, byte('a'+5))
	}
	if x>>6&1 != 0 {
		b = append(b, byte('a'+6))
	}
	if x>>7&1 != 0 {
		b = append(b, byte('a'+7))
	}
	if x>>8&1 != 0 {
		b = append(b, byte('a'+8))
	}
	if x>>9&1 != 0 {
		b = append(b, byte('a'+9))
	}
	if x>>10&1 != 0 {
		b = append(b, byte('a'+10))
	}
	if x>>11&1 != 0 {
		b = append(b, byte('a'+11))
	}
	return string(b)
}

func Array(x int) [4]int {
	var a [4]int
	if x>>0&1 != 0 {
		a[0] += 0
	}
	if x>>1&1 != 0 {
		a[1] += 1
	}
	if x>>2&1 != 0 {
		a[2] += 2
	}
	if x>>3&1 != 0 {
		a[3] += 3
	}
	if x>>4&1 != 0 {
		a[0] += 4
	}
	if x>>5&1 != 0 {
		a[1] += 5
	}
	if x>>6&1 != 0 {
		a[2] += 6
	}
	if x>>7&1 != 0 {
		a[3] += 7
	}
	if x>>8&1 != 0 {
		a[0] += 8
	}
	if x>>9&1 != 0 {
		a[1] += 9
	}
	if x>>10&1 != 0 {
		a[2] += 10
	}
	if x>>11&1 != 0 {
		a[3] += 11
	}
	return a
}

func Nested(x, y int) int {
	n := 0
	if y > 2 {
		if x>>0&1 != 0 {
			n += 0
		}
		if x>>1&1 != 0 {
			n += 1
		}
		if x>>2&1 != 0 {
			n += 2
		}
		if x>>3&1 != 0 {
			n += 3
		}
		if x>>4&1 != 0 {
			n += 4
		}
		if x>>5&1 != 0 {
			n += 5
		}
		if x>>6&1 != 0 {
			n += 6
		}
	} else {
		if x>>0&1 != 0 {
			n -= 0
		}
		if x>>1&1 != 0 {
			n -= 1
		}
		if x>>2&1 != 0 {
			n -= 2
		}
		if x>>3&1 != 0 {
			n -= 3
		}
		if x>>4&1 != 0 {
			n -= 4
		}
		if x>>5&1 != 0 {
			n -= 5
		}
		if x>>6&1 != 0 {
			n -= 6
		}
	}
	if n>>0&1 != 0 {
		n += x * 0
	}
	if n>>1&1 != 0 {
		n += x * 1
	}
	if n>>2&1 != 0 {
		n += x * 2
	}
	if n>>3&1 != 0 {
		n += x * 3
	}
	if n>>4&1 != 0 {
		n += x * 4
	}
	return n
}
