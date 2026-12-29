// Package ends lends slices of package variables to other packages.
package ends

var none = []byte{0, 7}

var steps = []int{3, 5, 8}

var words = []string{"", "a", "b"}

// None gives the slice itself.
func None() []byte { return none }

// End gives the slice itself or a new one.
func End(key []byte) []byte {
	end := make([]byte, len(key))
	copy(end, key)
	for i := len(end) - 1; i >= 0; i-- {
		if end[i] < 0xff {
			end[i]++
			return end[:i+1]
		}
	}
	return none
}

func Steps(n int) []int {
	if n > 3 {
		return steps
	}
	return steps[1:]
}

func Words() []string { return words }

type Range struct {
	From, To []byte
	Limit    int
}

func All(limit int) Range { return Range{From: none, To: none[1:], Limit: limit} }
