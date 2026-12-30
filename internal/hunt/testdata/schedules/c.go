package schedules

// One struct with two names in a call that is part of an expression.

type twin struct {
	At, N int
	D     []byte
}

func bothTwin(a, b *twin) int { a.At++; b.At++; return a.At }

func D1(n int) int { c := twin{At: n}; return bothTwin(&c, &c) }

func resetTwin(a, b *twin) int { *a = twin{N: 3}; return b.At + b.N }

func D2(n int) int { c := twin{At: n}; return resetTwin(&c, &c) }

func oldTwin(a, b *twin) int { x := *a; b.At += 5; return x.At*10 + a.At }

func D3(n int) int { c := twin{At: n}; return oldTwin(&c, &c) }

func D4(n int) int {
	c := twin{At: n}
	if bothTwin(&c, &c) > 3 {
		return c.At
	}
	return -c.At
}

func swapTwin(a, b *twin) int { *a, *b = *b, *a; a.At++; return b.At }

func D5(n int) int { c := twin{At: n}; d := twin{At: 2 * n}; return swapTwin(&c, &d)*100 + 1 }

func D6(n int) int {
	c := twin{At: n}
	d := twin{At: 2 * n}
	x := swapTwin(&c, &d)
	return x*100 + c.At*10 + d.At
}

func D7(n int) int { c := twin{At: n}; x := bothTwin(&c, &c); return x*100 + c.At }

func sameTwin(a, b *twin) bool { a.At++; return a == b }

func D8(n int) bool { c := twin{At: n}; return sameTwin(&c, &c) }

func D9(n int) bool { c := twin{At: n}; d := c; return sameTwin(&c, &d) }

func moveTwin(p *twin, by int) int { p.At += by; return p.At }

func D10(n int) int { c := twin{At: n}; return moveTwin(&c, c.At) }

func D11(n int) int { c := twin{At: n}; return bothTwin(&c, &c) + n }

func D12(n int) int { c := twin{At: n}; return c.At + bothTwin(&c, &c) }

func D13(n int) int { c := twin{At: n}; return moveTwin(&c, moveTwin(&c, 1)) }

func rebindTwin(a, b *twin) int { a = b; a.At++; return b.At }

func D14(n int) int { c := twin{At: n}; d := twin{At: 7}; return rebindTwin(&c, &d) }

func D15(n int) int { c := twin{At: n}; return rebindTwin(&c, &c) }

func fieldTwin(a *twin, p *int) int { a.At = 1; *p = 9; return a.At }

func D16(n int) int { c := twin{At: n}; return fieldTwin(&c, &c.At) }

func D17(n int) (int, int) { c := twin{At: n}; return bothTwin(&c, &c), 4 }

func D18(n int) (r int) { c := twin{At: n}; defer func() { r += c.At }(); return bothTwin(&c, &c) }

func valTwin(a *twin, v twin) int { a.At++; return v.At }

func D19(n int) int { c := twin{At: n}; return valTwin(&c, c) }
