package functions

// Total passes a literal that changes a named result.
func Total(xs []int) (total int) {
	each(xs, func(x int) { total += x })
	return total
}

// Mixed reads a number beside a call that changes it. Go leaves the order open.
func Mixed(n int) int {
	next := func() int { n++; return n }
	return next()*10 + n
}

func numbers(from int) func() int {
	return func() int { from++; return from }
}

// Numbers gets a function that counts its calls.
func Numbers(n int) int {
	next := numbers(n)
	return next() + next()*10
}

// Chosen decides which function to call.
func Chosen(up bool, x int) int {
	f := offset(1)
	if up {
		f = offset(2)
	}
	return f(x)
}

// Unknown gets a function from its caller. Its model is that of a call to code
// from outside.
func Unknown(f func(int) int, x int) int { return apply(f, x) }

type job struct {
	run func(int) int
	at  int
}

// Kept puts a function in a struct.
func Kept(x int) int {
	j := job{run: offset(1), at: x}
	return j.run(j.at)
}

// Recursive makes a literal that calls itself.
func Recursive(n int) int {
	var f func(int) int
	f = func(x int) int {
		if x <= 0 {
			return 0
		}
		return x + f(x-1)
	}
	return f(n)
}

func several(n int) (func(int) int, bool) { return offset(n), n > 0 }

// Several gets a function beside another result.
func Several(n int) int {
	f, ok := several(n)
	if !ok {
		return 0
	}
	return f(1)
}

// Absent calls a nil function, which panics.
func Absent(x int) int { return apply(nil, x) }

// Unordered reads a field beside a call that changes it. Go leaves the order open.
func Unordered(n int) int {
	c := counter{n: n}
	return apply(func(x int) int { return c.next() + x }, 1)*10 + c.n
}

// Outlived keeps functions that change a variable of their own pass.
func Outlived(n int) int {
	var fs []func(int) int
	for _, f := range []func(int) int{offset(1), offset(2)} {
		sum := f(n)
		fs = append(fs, func(x int) int { sum += x; return sum })
	}
	return fs[0](1) + fs[1](2)
}
