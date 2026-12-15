package text

func Concat(s, t string) string { return s + t }
func Runes(s string) int {
	for i := range s {
		return i
	}
	return -1
}
