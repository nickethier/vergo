package found

// Structs with functions, in a list. The copy of the code kept the value of each
// field in place of the struct, so a write to the field changed the variable that
// the value came from.
type step struct {
	N   int
	Run func(int) int
}

func plus(k int) func(int) int { return func(x int) int { return x + k } }

func twice(yield func(int) bool) {
	if !yield(1) {
		return
	}
	yield(2)
}

func raise(steps []step) {
	for i := range steps {
		steps[i].N++
	}
}

func KeptField(x int) (int, int) {
	steps := []step{{N: x, Run: plus(1)}}
	steps[0].N += 4
	return x, steps[0].N
}

func KeptAfterLoop(x int) (int, int) {
	for range twice {
	}
	steps := []step{{N: 1}, {N: x}}
	steps[1].N++
	return x, steps[1].N
}

func KeptAddress(x int) int {
	for range twice {
	}
	steps := []step{{N: x}}
	n := &steps[0].N
	*n = 7
	return x
}

func KeptSecondName(x int) (int, int) {
	for range twice {
	}
	steps := []step{{N: x}, {N: 2}}
	same := steps
	same[0].N = 5
	return x, steps[0].N
}

func KeptAppend(x int) (int, int) {
	for range twice {
	}
	steps := []step{{N: x}, {N: 2}}
	more := append(steps, step{N: 1})
	more[0].N = 5
	return x, steps[0].N
}

func KeptHelper(x int) (int, int) {
	for range twice {
	}
	steps := []step{{N: x}}
	raise(steps)
	return x, steps[0].N
}

func KeptLiteral(x int) (int, int) {
	for range twice {
	}
	steps := []step{{N: x}}
	change := func() { steps[0].N = 4 }
	change()
	return x, steps[0].N
}

func KeptLoop(x, y int) (int, int, int) {
	for range twice {
	}
	steps := []step{{N: x}, {N: y}}
	for i := range steps {
		steps[i].N += i + 1
	}
	return x, y, steps[0].N
}
