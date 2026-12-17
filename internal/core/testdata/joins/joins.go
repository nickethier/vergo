package joins

func D12(x int) int {
	if x == 0 {
		x = 1
	}
	if x == 1 {
		x = 2
	}
	if x == 2 {
		x = 3
	}
	if x == 3 {
		x = 4
	}
	if x == 4 {
		x = 5
	}
	if x == 5 {
		x = 6
	}
	if x == 6 {
		x = 7
	}
	if x == 7 {
		x = 8
	}
	if x == 8 {
		x = 9
	}
	if x == 9 {
		x = 10
	}
	if x == 10 {
		x = 11
	}
	if x == 11 {
		x = 12
	}
	return x
}

func D24(x int) int {
	if x == 0 {
		x = 1
	}
	if x == 1 {
		x = 2
	}
	if x == 2 {
		x = 3
	}
	if x == 3 {
		x = 4
	}
	if x == 4 {
		x = 5
	}
	if x == 5 {
		x = 6
	}
	if x == 6 {
		x = 7
	}
	if x == 7 {
		x = 8
	}
	if x == 8 {
		x = 9
	}
	if x == 9 {
		x = 10
	}
	if x == 10 {
		x = 11
	}
	if x == 11 {
		x = 12
	}
	if x == 12 {
		x = 13
	}
	if x == 13 {
		x = 14
	}
	if x == 14 {
		x = 15
	}
	if x == 15 {
		x = 16
	}
	if x == 16 {
		x = 17
	}
	if x == 17 {
		x = 18
	}
	if x == 18 {
		x = 19
	}
	if x == 19 {
		x = 20
	}
	if x == 20 {
		x = 21
	}
	if x == 21 {
		x = 22
	}
	if x == 22 {
		x = 23
	}
	if x == 23 {
		x = 24
	}
	return x
}

func Swap(x, y, n int) (int, int) {
	for i := 0; i < n; i++ {
		if x > 0 {
			x, y = y, x
		}
		x, y = y+1, x
	}
	return x, y
}

func Early(x, y int) int {
	if x < 0 {
		return -1
	}
	a := x + y
	if x > 0 {
		_ = 1 / y
		x, y = y, x
	}
	if y == 3 {
		return a
	}
	return y / x
}

func JoinFault(x, y int) int {
	if x > 1 {
		x--
	}
	_ = x / y
	if y > 0 {
		x++
	}
	return x
}

// The inner merge immediately jumps to the outer merge.
func Nested(x, y int) int {
	if x > 0 {
		if y > 0 {
			x = y
		}
		x += 2
	}
	return x
}
