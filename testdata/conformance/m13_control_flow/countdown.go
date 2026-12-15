package flow

// Countdown needs exactly n+1 visits, including the final exit test.
func Countdown(n uint32, x uint64) uint64 {
	for n != 0 {
		n--
		x++
	}
	return x
}
