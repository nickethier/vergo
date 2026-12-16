package recursion

func Pending(n uint8) uint8 {
	if n == 0 {
		return 0
	}
	return 1 + Pending(n-1)
}
