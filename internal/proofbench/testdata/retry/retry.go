// Package retry contains small workloads for measuring proof budgets.
package retry

// Collect keeps one entry per key, overwriting a repeated key in place.
func Collect(a, b uint8) int {
	index := make(map[uint8]int)
	var out []uint8
	for _, x := range []uint8{a, b} {
		if i, ok := index[x]; ok {
			out[i] = x
		} else {
			index[x] = len(out)
			out = append(out, x)
		}
	}
	return len(out)
}

// Size returns the unsigned base-128 encoded length.
func Size(x uint16) int {
	n := 1
	for x >= 128 {
		x >>= 7
		n++
	}
	return n
}

func Local(host string) bool { return host == "localhost" || host == "127.0.0.1" || host == "::1" }
