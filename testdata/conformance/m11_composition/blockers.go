package composition

// Negative conformance cases that must remain blocked in M11.

func LateFault(s []uint64, i int, d uint64) uint64 {
	s[i] = 1
	return 10 / d
}

type Name string

func RuneToName(a rune) Name {
	return Name(a)
}
