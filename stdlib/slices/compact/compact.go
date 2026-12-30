// Made from CompactFunc in Go's slices/slices.go by compact_test.go. Do not edit.

package compact

func Original(list S, rel []bool, width uint32) S {
	eq := func(a, b uint32) bool { return related(a, b, rel, width) }
	s := append(S(nil), list...)
	if len(s) < 2 {
		return s
	}
	for k := 1; k < len(s); k++ {
		if eq(s[k], s[k-1]) {
			from := k
			for k2 := 1; k2 < len(s)-from; k2++ {
				if !eq(s[from+k2], s[from+k2-1]) {
					s[k] = s[from+k2]
					k++
				}
			}

			for i := range s[k:] {
				s[k+i] = 0
			}
			return s[:k]
		}
	}
	return s
}
