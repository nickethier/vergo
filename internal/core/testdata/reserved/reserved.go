// Package reserved moves slices to larger memory before it appends to them.
package reserved

// Ends is strconv.appendQuotedWith without the escapes.
func Ends(b []byte, s string, end byte) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	b = append(b, end)
	b = append(b, s...)
	return append(b, end)
}

// Only may return its argument or a copy.
func Only(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return b
}

// Bytes counts two slices, and some more room.
func Bytes(b, more []byte) []byte {
	if cap(b)-len(b) < len(more)+3 {
		next := make([]byte, len(b), 8+len(more)+(len(b)))
		copy(next, b)
		b = next
	}
	return append(b, more...)
}

func Built(s string, k byte) string {
	b := []byte{k, 1}
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	b = append(b, s...)
	return string(b)
}

func FromNil(s string) int {
	var b []byte
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	b = append(b, 'x')
	return len(b)
}

func Each(b []byte, s string, times int) []byte {
	for i := 0; i < times && i < 3; i++ {
		if cap(b)-len(b) < len(s) {
			n := make([]byte, len(b), len(b)+1+len(s)+1)
			copy(n, b)
			b = n
		}
		b = append(b, s...)
	}
	return b
}

func Calls(s string) string { return string(Ends(nil, s, '"')) + string(Ends([]byte{7}, s, 8)) }
