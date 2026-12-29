// Package bytes changes the bytes and characters of a text in place.
package bytes

func A1(s string) string {
	b := []byte(s)
	for i, c := range b {
		if c >= 'a' && c <= 'z' {
			b[i] = c - 32
		}
	}
	return string(b)
}
func A2(s string, n int) string {
	b := []byte(s)
	if n >= 0 && n < len(b) {
		b[n] = 'x'
	}
	return string(b)
}
func A3(s string, n int) string { b := []byte(s); b[n] = 'x'; return string(b) + s }
func A4(s string) string {
	b := []byte(s)
	for i, j := 0, len(b)-1; i < j; i, j = i+1, j-1 {
		b[i], b[j] = b[j], b[i]
	}
	return string(b)
}
func A5(s string) string { b := []byte(s); c := b; c[0] = 'y'; return string(b) }
func A6(s string) string { b := []byte(s); t := string(b); b[0] = 'y'; return string(b) + t }
func A7(s string) string { r := []rune(s); r[0] = 'é'; return string(r) }
func A8(s string) string {
	r := []rune(s)
	for i, c := range r {
		if c == 'a' {
			r[i] = 'b'
		}
	}
	return string(r)
}
func A9(s string) (int, string) {
	b := []byte(s)
	n := 0
	for i := range b {
		if b[i] == 'a' {
			b[i] = '-'
			n++
		}
	}
	return n, string(b)
}
func A10(s string, k byte) string {
	b := []byte(s)
	for i := range b {
		b[i] ^= k
	}
	for i := range b {
		b[i] ^= k
	}
	return string(b)
}
func A11(s string) string { b := []byte(s); b = append(b, '!'); b[0] = '?'; return string(b) }
func A12(s string) string {
	o := ""
	for i := range 3 {
		b := []byte(s)
		b[i] = 'q'
		o += string(b)
	}
	return o
}
func A13(xs []byte) string { b := []byte(string(xs)); b[0] = 1; return string(b) + string(xs) }
func A14(s string) []byte  { b := []byte(s); b[len(b)-1] = 0; return b }

type T []byte

func A15(s string) string { b := T(s); b[0] = 'z'; return string(b) }
func A16(b []byte) string { t := []byte(T(b)); t[0] = 'z'; return string(b) }
func A17(s string) string { b := []byte(s); b[0]++; x := b[1:]; return string(b) + string(x) }
func A18(s string) string { b := []byte(s); x := b[1:]; b[1] = 'u'; return string(b) + string(x) }
