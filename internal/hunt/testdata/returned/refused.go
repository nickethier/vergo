package returned

// Vergo refuses these. A wrong model of one is easy to make.

// Two appends to one list write the same place.
func SecondAppend(x int) int {
	fs := append(fixed(), double) // It can have room for a fourth.
	a := append(fs, add(1))
	b := append(fs, times(5))
	return run(x, a...)*100 + run(x, b...)
}
func roomy(n int) []op {
	fs := []op{double, add(n)}
	fs = append(fs, add(1))
	return fs
}
func SecondAppendReturned(x int) int {
	fs := roomy(x)
	a := append(fs, add(1))
	b := append(fs, times(5))
	return run(x, a...)*100 + run(x, b...)
}

// Both calls return the same list, which has room.
func SameTwice(x int) int {
	fs := roomy(x)
	f := func() []op { return fs }
	a := append(f(), add(1))
	b := append(f(), times(5))
	return run(x, a...)*100 + run(x, b...)
}
func SameParameter(x int) int {
	fs := roomy(x)
	a := append(same(fs), add(1))
	b := append(fs, times(5))
	return run(x, a...)*100 + run(x, b...)
}
func grows(fs []op) ops { return func() []op { return append(fs, double) } }
func GrowsTwice(x int) int {
	fs := roomy(x)
	f := grows(fs)
	a := f()
	b := append(fs, times(5))
	return run(x, a...)*100 + run(x, b...)
}
func growsVariadic(fs ...op) ops { return func() []op { return append(fs, double) } }
func GrowsVariadic(x int) int {
	fs := roomy(x)
	f := growsVariadic(fs...)
	a := f()
	b := append(fs, times(5))
	return run(x, a...)*100 + run(x, b...)
}

// The caller changes the list that it passed.
func ChangedLater(x int) int {
	fs := []op{double, add(3)}
	f := keepsAll(fs...)
	fs[0] = add(100)
	return run(x, f()...)
}
func keepsAll(fs ...op) ops { return func() []op { return fs } }
func ChangedResult(x int) int {
	fs := []op{double, add(3)}
	f := keepsAll(fs...)
	f()[1] = times(9)
	return run(x, fs...)
}
func ChangedName(x int) int {
	fs := []op{double, add(3)}
	gs := same(fs)
	gs[0] = add(7)
	return run(x, fs...)
}
func Cut(x int) int {
	fs := []op{double, add(3), add(4)}
	f := keepsAll(fs...)
	gs := append(fs[:1], times(3))
	return run(x, f()...)*100 + run(x, gs...)
}

// More than one place that returns.
func early(a bool) []op {
	if a {
		return nil
	}
	return fixed()
}
func Early(x int, a bool) int { return run(x, early(a)...) }

// The rest of the statement can see when the call runs.
func Order(x int) int {
	n := x
	f := func() []op { n++; return []op{add(n)} }
	return n*1000 + run(x, f()...)
}
func OrderCalls(x int) int {
	n := x
	next := func() int { n *= 3; return n }
	f := func() []op { n++; return []op{add(n)} }
	return next()*1000 + run(x, f()...)
}
func OrderPanic(x, y int) int {
	f := func() []op { return []op{add(10 / y)} }
	return 10/x + run(x, f()...)
}
func ShortCut(x int) bool {
	n := 0
	f := func() []op { n++; return []op{add(n)} }
	ok := x > 3 && run(x, f()...) > 5
	return ok && n == 1
}
func Condition(x int) int {
	n := 0
	f := func() []op { n++; return []op{add(n)} }
	for run(x, f()...) < 10 {
		x++
	}
	return x*100 + n
}
func Deferred(x int) (r int) {
	n := 1
	f := func() []op { n++; return []op{func(y int) int { r = y; return r }} }
	defer run(x, f()...)
	return n
}
func deferred(n int) (out []op) {
	defer func() { out = append(out, add(n)) }()
	return []op{double}
}
func Defers(x int) int { return run(x, deferred(x)...) }

// The list depends on a loop.
func looped(n int) []op {
	var fs []op
	for i := range n {
		fs = append(fs, add(i))
	}
	return fs
}
func Looped(x int) int { return run(x, looped(x&3)...) }
func recursive(n int) []op {
	if n > 0 {
		n--
	}
	return append(recursive(n), add(n))
}
func Recursive(x int) int {
	if x != 0 {
		return x
	}
	return run(x, recursive(3)...)
}

// Which function returns the list depends on the input.
func Chosen(x int, a bool) int {
	f := fixed
	if a {
		f = emptyList
	}
	return run(x, f()...)
}
func beside(n int) ([]op, error) { return []op{add(n)}, nil }
func Beside(x int) int {
	fs, err := beside(x)
	if err != nil {
		return 0
	}
	return run(x, fs...)
}
func MaybeNil(a bool) bool { return maybeNil(a) == nil }
func NilCall(x int) int {
	var f ops
	return run(x, f()...)
}
func GenericCut(x, y int) int {
	for _, f := range generic(double, y) {
		x = f(x)
	}
	return x
}

func Tuple(x, y int) int {
	a, b := pair(x, y), fixed()
	return run(x, a...) + run(y, b...)
}
func TwoRuns(x, y int) int { return run(x, fixed()...) + run(y, pair(x, 1)...) }

// The loop has a label that code jumps to, and changes a counter in its list.
func LabeledOrder(xs []int, x int) int {
	n := 0
	mk := func() []op { n++; return []op{add(n), double} }
outer:
	for i := range xs {
	inner:
		for j, f := range mk() {
			x = f(x) + j
			if x%7 == 3 {
				continue outer
			}
			if x%5 == 2 {
				break inner
			}
		}
		x += i
	}
	return x*10 + n
}
