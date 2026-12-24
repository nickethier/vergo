package scanning

func digit(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// Bytes keeps a slice from one visit to the next.
func Bytes(b []byte) int {
	n := 0
	for len(b) > 0 {
		b = b[:len(b)-1]
		n++
	}
	return n
}
