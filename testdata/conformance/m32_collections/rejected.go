package collections

func Late(s Stream, i, j int) Sample { s[i] = 1; return s[j] }
func Two(s, t Stream, i int)         { t[i] = s[i] }
func Nested(a []Pair) Pair           { return a[0] }
func Escape(s Stream) Stream         { return s[:1] }

// A bounds fault after the visible store would require a panic post-state.
func Cut(s Stream, i int) int {
	s[0] = 1
	return len("ok"[i:])
}
