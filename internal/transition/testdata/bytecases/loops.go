// Package bytecases supplies independent byte-loop tests and deliberate bugs.
package bytecases

// Countdown has one loop-carried value, initialized from the input.
func Countdown(n uint8) uint8 {
	for n > 1 {
		n -= 2
	}
	return n
}

// Fibonacci requires reading both original values before either is replaced.
func Fibonacci(n uint8) uint8 {
	a, b := uint8(0), uint8(1)
	for i := uint8(0); i < n; i++ {
		a, b = b, a+b
	}
	return a
}

// Branch has a second return site and an internal join before the back edge.
func Branch(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i < n; i++ {
		if i == 42 {
			return s + 1
		}
		if i < 10 {
			s -= i
		} else {
			s += i
		}
	}
	return s
}

// DropLast omits the final addition of Sum8.
func DropLast(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i+1 < n; i++ {
		s += i
	}
	return s
}

// Stalled never reaches 255 because every increment preserves even parity.
// Exercise this function through the bounded evaluators only.
func Stalled(n uint8) uint8 {
	i := uint8(0)
	for i < n {
		i += 2
	}
	return i
}
