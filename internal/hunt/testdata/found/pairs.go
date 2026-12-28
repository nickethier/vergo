package found

// Calls with two pointers to structs. The compiler took a pointer that the
// function writes through for one that it ignores, so the call did nothing.
type pair struct{ A, B int }

func (p *pair) to(q *pair) { *q = *p }

func copyPair(p, q *pair) { *q = *p }

func clearPair(n int, p *pair) { *p = pair{A: n} }

func replacePair(p, q *pair) int {
	*q = pair{1, 2}
	return p.A
}

func setOne(first bool, p, q *pair) {
	at := q
	if first {
		at = p
	}
	*at = pair{9, 9}
}

func PairMethod(x int) int {
	p, q := pair{x, 1}, pair{}
	p.to(&q)
	return q.A*10 + q.B
}

func PairCopy(p, q pair) pair {
	copyPair(&p, &q)
	return q
}

func PairClear(x int) int {
	p := pair{x, x}
	clearPair(1, &p)
	return p.A*10 + p.B
}

func PairReplace(x int) int {
	p, q := pair{x, x}, pair{x, x}
	n := replacePair(&p, &q)
	return n*10 + q.A
}

func PairChoice(x int) int {
	p, q := pair{x, 1}, pair{2, x}
	setOne(x > 1, &p, &q)
	return p.A*10 + q.B
}
