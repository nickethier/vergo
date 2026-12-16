package collections

type Sample int16
type Pair [2]Sample
type Stream []Sample

func Replace(a Pair, i int, v Sample) (Pair, Pair) {
	b := a
	b[i] = v
	return a, b
}

func Share(s Stream, i int, v Sample) Sample {
	alias := s
	alias[i] = v
	return s[i]
}
