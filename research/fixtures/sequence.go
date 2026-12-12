package fixtures

// MoveTwice attempts both transfers, including when the first is rejected.
func MoveTwice(p Pool, n, m uint64) (Pool, bool, bool) {
	q, first := Move(p, n)
	r, second := Move(q, m)
	return r, first, second
}
