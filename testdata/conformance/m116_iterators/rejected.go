package loops

import "iter"

func finished(n int, done *bool) iter.Seq[int] {
	return func(yield func(int) bool) {
		for i := range n {
			if !yield(i) {
				break
			}
		}
		*done = true
	}
}

// Finished has an iterator that goes on after the loop is over.
func Finished(n int) bool {
	done := false
	for i := range finished(n, &done) {
		if i == 1 {
			break
		}
	}
	return done
}

// Every gets an iterator that it does not know.
func Every(seq iter.Seq[int]) int {
	sum := 0
	for x := range seq {
		sum += x
	}
	return sum
}

// First depends on which key comes first.
func First(xs []int) int {
	for x := range tally(xs) {
		return x
	}
	return 0
}

// Stopped adds up a part of the keys, and the order decides which.
func Stopped(xs []int) int {
	sum := 0
	for x := range tally(xs) {
		sum += x
		if x > 2 {
			break
		}
	}
	return sum
}

// Inverse panics for some orders and returns for others.
func Inverse(xs []int) bool {
	for x, n := range tally(xs) {
		if n > 1 {
			return true
		}
		if 6/x > 5 {
			return true
		}
	}
	return false
}

// Swapped changes a struct that holds a function.
func Swapped(x int) int {
	f := times(2)
	f.Of = nil
	if f.Of == nil {
		return x
	}
	return f.Of(x)
}
