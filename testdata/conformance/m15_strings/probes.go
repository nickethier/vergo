package text

func Prefix(s, p string) bool          { return len(s) >= len(p) && s[:len(p)] == p }
func Window(s string, i, j int) string { return s[i:j] }
func At(s string, i int) byte          { return s[i] }
func Literal(s string) bool            { return s == "\xff\x00" }
func Tail(s string, i int) string      { return s[i:] }

// Decode returns the Unicode scalar value and bytes consumed by the first rune.
func Decode(s string) (uint32, int) {
	if len(s) == 0 {
		return 0xfffd, 0
	}
	a := s[0]
	if a < 0x80 {
		return uint32(a), 1
	}
	if a < 0xc2 || a > 0xf4 || len(s) < 2 {
		return 0xfffd, 1
	}
	b := s[1]
	if b&0xc0 != 0x80 {
		return 0xfffd, 1
	}
	if a < 0xe0 {
		return uint32(a&31)<<6 | uint32(b&63), 2
	}
	if len(s) < 3 {
		return 0xfffd, 1
	}
	c := s[2]
	if c&0xc0 != 0x80 {
		return 0xfffd, 1
	}
	if a < 0xf0 {
		if a == 0xe0 && b < 0xa0 {
			return 0xfffd, 1
		}
		if a == 0xed && b >= 0xa0 {
			return 0xfffd, 1
		}
		return uint32(a&15)<<12 | uint32(b&63)<<6 | uint32(c&63), 3
	}
	if len(s) < 4 {
		return 0xfffd, 1
	}
	d := s[3]
	if d&0xc0 != 0x80 {
		return 0xfffd, 1
	}
	if a == 0xf0 && b < 0x90 {
		return 0xfffd, 1
	}
	if a == 0xf4 && b >= 0x90 {
		return 0xfffd, 1
	}
	return uint32(a&7)<<18 | uint32(b&63)<<12 | uint32(c&63)<<6 | uint32(d&63), 4
}
