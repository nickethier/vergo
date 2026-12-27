package reserved

// Vergo has to reject everything in this file. The first functions could tell
// if the slice was moved.

func Forked(s string) ([]byte, []byte) {
	b := []byte{1, 2}
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return append(b, 3), append(b, 4)
}

func ForkedNil(s string) ([]byte, []byte) {
	var b []byte
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return append(b, 3), append(b, 4)
}

func ForkedArgument(b []byte, s string) ([]byte, []byte) {
	c := b
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return append(b, 3), append(c, 4)
}

func Stored(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	b[0] = 1
	return b
}

func Shared(s string) byte {
	b := []byte{1, 2}
	c := b
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	b[0] = 9
	b = append(b, 1)
	return c[0] + b[0]
}

func IsNil(s string) bool {
	var b []byte
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return b == nil
}

func Capacity(b []byte, s string) int {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+1+len(s)+1)
		copy(n, b)
		b = n
	}
	return cap(b)
}

// These are not quite such a statement.

func Other(b []byte, s string) []byte {
	if cap(b)-len(b) > len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func Whole(b []byte, s string) []byte {
	if cap(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func Longer(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b)+1, len(b)+len(s)+1)
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func TooSmall(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(s))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func Less(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s)-1)
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func Double(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), 2*cap(b)+len(b))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func Backward(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(b, n)
		b = n
	}
	return append(b, s...)
}

func NotCopied(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, s)
		b = n
	}
	return append(b, s...)
}

func Cut(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n[:0]
	}
	return append(b, s...)
}

func More(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
		s = ""
	}
	return append(b, s...)
}

func Else(b []byte, s string) []byte {
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
	} else {
		s = ""
	}
	return append(b, s...)
}

func Counted(b []byte, s string) []byte {
	if cap(b)-len(b) < count(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}

func count(s string) int {
	if s == "" {
		panic("empty")
	}
	return len(s)
}

type buffer struct{ b []byte }

func Field(x buffer, s string) []byte {
	if cap(x.b)-len(x.b) < len(s) {
		n := make([]byte, len(x.b), len(x.b)+len(s))
		copy(n, x.b)
		x.b = n
	}
	return append(x.b, s...)
}

// A model of memory would say that b stays where it is.
func Words(b, more []uint64) []uint64 {
	if cap(b)-len(b) < len(more) {
		n := make([]uint64, len(b), len(b)+len(more))
		copy(n, b)
		b = n
	}
	return append(b, more...)
}

// Here copy and cap are other functions.
func Renamed(b []byte, s string) []byte {
	copy := func(a, b []byte) {}
	if cap(b)-len(b) < len(s) {
		n := make([]byte, len(b), len(b)+len(s))
		copy(n, b)
		b = n
	}
	return append(b, s...)
}
