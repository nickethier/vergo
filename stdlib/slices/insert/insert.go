// Made from Go's slices/slices.go by insert_test.go. Do not edit.

package insert

func insert(mem []uint64, s part, i int, v part) ([]uint64, part) {
	_ = s.from(i) // bounds check

	m := v.len
	if m == 0 {
		return mem, s
	}
	n := s.len
	if i == n {
		return join(mem, s, v)
	}
	if n+m > s.cap {
		// Use append rather than make so that we bump the size of
		// the slice up to the next storage class.
		// This is what Grow does but we don't call Grow because
		// that might copy the values twice.
		mem, s2 := grow(mem, s.to(i), n+m-i)
		mem = move(mem, s2.from(i), v)
		mem = move(mem, s2.from(i+m), s.from(i))
		return mem, s2
	}
	s = s.to(n + m)

	// before:
	// s: aaaaaaaabbbbccccccccdddd
	//            ^   ^       ^   ^
	//            i  i+m      n  n+m
	// after:
	// s: aaaaaaaavvvvbbbbcccccccc
	//            ^   ^       ^   ^
	//            i  i+m      n  n+m
	//
	// a are the values that don't move in s.
	// v are the values copied in from v.
	// b and c are the values from s that are shifted up in index.
	// d are the values that get overwritten, never to be seen again.

	if !overlaps(v, s.from(i+m)) {
		// Easy case - v does not overlap either the c or d regions.
		// (It might be in some of a or b, or elsewhere entirely.)
		// The data we copy up doesn't write to v at all, so just do it.

		mem = move(mem, s.from(i+m), s.from(i))

		// Now we have
		// s: aaaaaaaabbbbbbbbcccccccc
		//            ^   ^       ^   ^
		//            i  i+m      n  n+m
		// Note the b values are duplicated.

		mem = move(mem, s.from(i), v)

		// Now we have
		// s: aaaaaaaavvvvbbbbcccccccc
		//            ^   ^       ^   ^
		//            i  i+m      n  n+m
		// That's the result we want.
		return mem, s
	}

	// The hard case - v overlaps c or d. We can't just shift up
	// the data because we'd move or clobber the values we're trying
	// to insert.
	// So instead, write v on top of d, then rotate.
	mem = move(mem, s.from(n), v)

	// Now we have
	// s: aaaaaaaabbbbccccccccvvvv
	//            ^   ^       ^   ^
	//            i  i+m      n  n+m

	mem = rotateRight(mem, s.from(i), m)

	// Now we have
	// s: aaaaaaaavvvvbbbbcccccccc
	//            ^   ^       ^   ^
	//            i  i+m      n  n+m
	// That's the result we want.
	return mem, s
}

func overlaps(a, b part) bool {
	if a.len == 0 || b.len == 0 {
		return false
	}
	// TODO: use a runtime/unsafe facility once one becomes available. See issue 12445.
	// Also see crypto/internal/fips140/alias/alias.go:AnyOverlap
	return a.at <= b.at+(b.len-1) &&
		b.at <= a.at+(a.len-1)
}

func rotateRight(mem []uint64, s part, r int) []uint64 {
	return rotateLeft(mem, s, s.len-r)
}

func rotateLeft(mem []uint64, s part, r int) []uint64 {
	mem = reverse(mem, s.to(r))
	mem = reverse(mem, s.from(r))
	return reverse(mem, s)
}

func reverse(mem []uint64, s part) []uint64 {
	for i, j := 0, s.len-1; i < j; i, j = i+1, j-1 {
		mem = swap(mem, s.at+i, s.at+j)
	}
	return mem
}
