package text

func Join(a, b string) string        { return a + b }
func Before(a, b string) bool        { return a < b }
func Copy(s string, b []byte) string { return string([]byte(s)) + string(b) }
func Find(s string, target rune) int {
	for i, r := range s {
		if r == target {
			return i
		}
	}
	return -1
}
func Count(s string) int {
	n := 0
	for range s {
		n++
	}
	return n
}
func Mutable(s string) byte { b := []byte(s); b[0] = 1; return b[0] }

func Snapshot(b []byte) string { return string(b) }
