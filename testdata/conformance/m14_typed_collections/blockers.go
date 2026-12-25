package collections

func NestedWindow(b [][]byte) byte { return b[0][0] }

func Borrowed(a *[4]byte) byte { return a[0] }

func Escape(b []byte) []byte { return b[:1] }
