// Package scalars contains small verification examples and a deliberate defect.
package scalars

// Fits reports whether adding requested to used stays within capacity.
func Fits(capacity, used, requested uint64) bool {
	return used <= capacity && requested <= capacity-used
}

// FitsRewrite expresses the same decision with an early return and renamed inputs.
func FitsRewrite(limit, occupied, delta uint64) bool {
	if occupied > limit {
		return false
	}
	return delta <= limit-occupied
}

// FitsWrap is a negative control. Unsigned overflow can make a request appear to fit.
func FitsWrap(capacity, used, requested uint64) bool {
	return used+requested <= capacity
}

// Quot computes integer division and panics for a zero divisor.
func Quot(dividend, divisor uint64) uint64 {
	return dividend / divisor
}

// Grant awards as much of the request as the remaining capacity allows.
func Grant(ceiling, allocated, sought uint64) uint64 {
	if allocated < ceiling {
		available := ceiling - allocated
		if sought < available {
			return sought
		}
		return available
	}
	return 0
}
