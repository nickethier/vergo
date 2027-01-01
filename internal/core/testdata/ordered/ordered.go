// Package ordered exercises SSA instructions that compete for the same operands.
package ordered

import "unsafe"

func Copy(s string, n int) (string, int) {
	q := 100 / n
	b := make([]byte, len(s))
	copy(b, s)
	text := unsafe.String(&b[0], len(b))
	return text, q + int(s[n])
}

type Pair struct{ A, B uint64 }

func (p *Pair) Update(x uint64) {
	p.A = x
	p.B = 100 / x
	p.A = p.B + 1
}

func Built(n int) int {
	b := make([]int, n)
	b[0] = n
	return b[n-1]
}

func change(p *Pair) bool { p.A++; return p.A == 0 }

func Helper(x uint64) uint64 {
	p := Pair{A: x}
	q := p
	if change(&p) {
		return q.A
	}
	return p.A
}

func Closure(x uint64) uint64 {
	p := Pair{A: x}
	q := p
	f := func() { p.B = q.A; q.A++ }
	f()
	return p.B + q.A
}
