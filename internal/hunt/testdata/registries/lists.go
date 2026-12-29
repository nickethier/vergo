// Package registries keeps functions in lists, maps and structs that change.
package registries

type op func(int) int

func add(n int) op     { return func(x int) int { return x + n } }
func double(x int) int { return x * 2 }
func run(x int, fs ...op) int {
	for _, f := range fs {
		x = f(x)
	}
	return x
}

// Lists that grow on some paths.

func Maybe(x int, a, b bool) int {
	fs := []op{add(1)}
	if a {
		fs = append(fs, double)
	}
	if b {
		n := x * 3
		fs = append(fs, add(n), double)
		x = 5
	}
	return run(x, fs...)*10 + len(fs)
}
func MaybeElse(x int, a bool) int {
	var fs []op
	if a {
		fs = append(fs, double, add(3))
	} else {
		fs = append(fs, add(x))
	}
	fs = append(fs, add(7))
	return run(x, fs...)*10 + len(fs)
}
func MaybeNil(x int, a, b bool) int {
	var fs []op
	n := 0
	if fs == nil {
		n++
	}
	if a {
		fs = append(fs, double)
		if fs == nil {
			n += 100
		}
	}
	if fs == nil {
		n += 2
	}
	if b {
		fs = append(fs, add(1))
	}
	if fs != nil && len(fs) > 1 {
		n += 10
	}
	return run(x, fs...)*100 + n
}
func MaybeSwitch(x, k int) int {
	fs := []op{}
	switch {
	case k > 5:
		fs = append(fs, add(k))
		if k == 7 {
			break
		}
		fs = append(fs, double)
		fallthrough
	case k < 0:
		fs = append(fs, add(1000))
	default:
		fs = append(fs, add(1), add(2))
	}
	return run(x, fs...)*10 + len(fs)
}
func MaybeIndex(x int, a, b bool) int {
	fs := []op{double}
	if a {
		fs = append(fs, add(1))
	}
	fs = append(fs, add(2))
	for i, f := range fs {
		if i == 1 && b {
			continue
		}
		x = f(x)*3 + i
	}
	return x
}
func MaybeIndexed(x int, a bool) int {
	fs := []op{double}
	if a {
		fs = append(fs, add(1))
	}
	fs = append(fs, add(2))
	for i := range fs {
		x += fs[i](i) * 2
	}
	return x
}
func Back(x int, a, b bool) int {
	fs := []op{double, add(5)}
	if a {
		fs = append(fs, add(1))
	}
	if b {
		fs = append(fs, double)
	}
	for i := len(fs) - 1; i >= 0; i-- {
		if i == 1 && a {
			continue
		}
		x = fs[i](x)*2 + i
	}
	for i := 0; i < len(fs); i++ {
		x = fs[i](x) - i
	}
	return x
}
func BackPlain(x int) int {
	fs := []op{double, add(5), add(x)}
	for i := len(fs) - 1; i > -1; i-- {
		x = fs[i](x)*2 + i
		if x > 50 {
			return x
		}
	}
	return -x
}

// The functions keep values from when they were added.
func Kept(x int, a bool) int {
	fs := []op{}
	n := x
	if a {
		fs = append(fs, add(n))
		n++
		fs = append(fs, add(n))
	}
	n += 100
	return run(x, fs...) + n
}

// The function shares a variable from before the list.
func Shared(x int, a bool) int {
	n := 1
	fs := []op{double}
	if a {
		fs = append(fs, func(y int) int { n += y; return n })
	}
	n = 10
	for _, f := range fs {
		x = f(x)
	}
	return x*100 + n
}

type rule struct {
	name string
	cost int
	when func(int) bool
	then op
}

func Structs(x int, a bool) int {
	rules := []rule{{name: "a", cost: 1, when: func(n int) bool { return n > 3 }, then: double}}
	if a {
		rules = append(rules, rule{"bcd", x, func(n int) bool { return n > x }, add(x)}, rule{name: "e"})
	}
	rules = append(rules, rule{cost: 9, then: add(1)})
	for i, r := range rules {
		if r.when != nil && !r.when(x) {
			x += i
			continue
		}
		if r.then != nil {
			x = r.then(x) + len(r.name)
		}
		x += r.cost
	}
	return x*10 + len(rules)
}
func Late(x int, a bool) int {
	fs := []op{double}
	if x < 0 {
		return run(x, fs...)
	}
	if a {
		fs = append(fs, add(1))
		x = run(x, fs...)
	}
	more := fs
	if x > 10 {
		return len(more)
	}
	return run(x, more...)
}
func InLoop(xs []int) int {
	sum := 0
	for _, x := range xs {
		fs := []op{add(1)}
		if x > 2 {
			fs = append(fs, double)
		}
		sum = run(sum+x, fs...)
	}
	return sum
}
func Both(x int, a, b bool) int {
	fs := []op{}
	if a {
		gs := []op{add(1)}
		if b {
			gs = append(gs, double)
		}
		fs = append(fs, gs...)
		fs = append(fs, gs...)
	}
	return run(x, fs...)*10 + len(fs)
}

// Refused: two appends to one list write the same place.
func Overwritten(x int) int {
	fs := []op{add(1)}
	fs = append(fs, add(2))
	fs = append(fs, add(3))
	a := append(fs, add(10))
	b := append(fs, add(20))
	return run(x, a...)*2 + run(x, b...)
}
func more(x int, fs []op) int {
	fs = append(fs, add(1000))
	return run(x, fs...)
}
func OverwrittenInside(x int) int {
	fs := []op{add(1)}
	fs = append(fs, add(2))
	fs = append(fs, add(3))
	a := append(fs, add(10))
	y := more(x, fs)
	return run(x, a...)*2 + y
}
func OverwrittenMaybe(x int, c bool) int {
	fs := []op{add(1)}
	fs = append(fs, add(2))
	fs = append(fs, add(3))
	a := append(fs, add(10))
	if c {
		fs = append(fs, add(20))
	}
	return run(x, a...)*2 + run(x, fs...)
}

// Refused: the list grows in a loop.
func Grows(x, n int) int {
	fs := []op{}
	for i := range min(n, 5) {
		fs = append(fs, add(i))
	}
	return run(x, fs...)
}
func GrowsInside(x int, a bool) int {
	fs := []op{add(1)}
	for i := 0; i < len(fs) && i < 4; i++ {
		x = fs[i](x)
		fs = append(fs, add(i))
	}
	return x
}
