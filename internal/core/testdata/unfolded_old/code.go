//go:build go1.21

package unfolded

type pair struct{ a, b int }

func SharedVariable(n int) int {
	var fs []func() int
	for _, k := range []*pair{{1, n}, {2, n}} {
		fs = append(fs, func() int { return k.a*100 + k.b })
	}
	return fs[0]() + fs[1]()
}
