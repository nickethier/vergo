package helperviews

func window(x []uint64, n int) []uint64 { return x[n:] }

// ShiftRight writes through a nested view, including the saved root's spare cells.
func ShiftRight(x []uint64) []uint64 {
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[:4]
	dst := window(y[1:], 1)
	copy(dst, y)
	return saved
}

// ShiftLeft reverses the overlap and reads from the helper's view.
func ShiftLeft(x []uint64) []uint64 {
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[:4]
	src := window(y[1:], 1)
	copy(y, src)
	return saved
}

// WatchAppend retains a wider observer than the capacity-limited destination.
func WatchAppend(x []uint64) []uint64 {
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[1:3]
	_ = append(y[1:2:4], x...)
	return saved
}

func IndexWrite(x []uint64) []uint64 {
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[1:4]
	dst := window(y[1:], 1)
	dst[1] = y[0]
	return saved
}

func move(x []uint64, n int) []uint64 {
	dst := x[n:]
	copy(dst, x)
	return dst
}

// The caller must see the helper’s move through the retained root.
func ThroughHelper(x []uint64) []uint64 {
	y := make([]uint64, 6)
	copy(y, x)
	saved := y[:4]
	_ = move(y[1:], 1)
	return saved
}

// No element is visible. The only accessible cells are spare capacity.
func Spare(x []uint64) []uint64 { return window(x, len(x)) }

// Both returns resume the same caller. Only the growth path separates
// the result from the caller's saved allocation.
func grow(dst, src []uint64) []uint64 {
	if len(src) == 0 {
		return dst
	}
	return append(dst, src...)
}
func AfterReturn(x []uint64) []uint64 {
	y := make([]uint64, 4)
	z := grow(y[1:2:4], x)
	z[0] = 9
	return y
}

// A pre-call scalar read remains a snapshot when the helper modifies its view.
func rewrite(dst []uint64, enabled bool) []uint64 {
	if enabled {
		dst[1] = 17
	}
	return dst
}
func SavedRead(x []uint64) []uint64 {
	y := make([]uint64, 2)
	copy(y, x)
	old := y[1]
	result := rewrite(y, true)
	result[0] = old
	return y
}
