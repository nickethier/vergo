package registries

import "slices"

func Goto(x int) int {
	n := 0
	fs := []op{double}
again:
	fs = append(fs, add(1))
	if n < 2 {
		n++
		goto again
	}
	return run(x, fs...)
}
func Skip(x int) int {
	fs := []op{double}
	if x > 3 {
		goto done
	}
	fs = append(fs, add(1))
done:
	return run(x, fs...)
}
func Labeled(x int, xs []int) int {
outer:
	for i, y := range xs {
		fs := []op{double}
		if y == 3 {
			continue outer
		}
		if y > 5 {
			fs = append(fs, add(y))
			if y == 9 {
				break outer
			}
			fs = append(fs, add(i))
		}
		for j, f := range fs {
			x = f(x)
			if x > 40 {
				continue outer
			}
			if x == j {
				break outer
			}
		}
		x++
	}
	return x
}
func LabeledList(x int, a, b bool) int {
	fs := []op{double, add(2)}
	if a {
		fs = append(fs, double)
	}
	if b {
		fs = append(fs, add(-20))
	}
outer:
	for i, f := range fs {
		for j := range 3 {
			x = f(x) + j
			if x > 60 {
				break outer
			}
			if x%5 == 0 {
				continue outer
			}
		}
		x += i
	}
	return x
}

type box struct {
	fs   []op
	seen []int
	last op
	n    int
}

func (b *box) add(n int, f op) int {
	if n < 0 {
		return -1
	}
	b.fs = append(b.fs, f)
	if n == 0 {
		return 0
	}
	b.seen = append(b.seen, n)
	b.n += n
	return b.n
}
func (b *box) apply(x int) int {
	if b == nil {
		return 0
	}
	for _, f := range b.fs {
		x = f(x)
	}
	return x + len(b.seen)
}
func (b *box) bump() int { b.n *= 2; return b.n }

func Early(x, m, k int) int {
	b := &box{}
	p := b.add(m, double)
	q := b.add(k, add(p))
	return b.apply(x)*100 + p*10 + q + b.n
}

// The argument changes the struct after Go has the function.
func Argument(x int) int {
	b := &box{n: x}
	b.add(1, double)
	return b.apply(b.bump())
}
func ArgumentList(x int) int {
	b := &box{n: x}
	return b.apply(b.add(3, double))
}
func ArgumentAppend(x int) int {
	b := &box{}
	b.add(b.bump()+1, add(b.bump()+x))
	b.add(b.n, func(y int) int { return y * x })
	return b.apply(x) + b.n
}
func Condition(x int) int {
	b := box{n: x}
	if b.add(x, double) > 3 && b.bump() > 20 {
		b.add(1, add(5))
	} else if b.bump() == 0 {
		return b.n - 1
	}
	return b.apply(x) + b.n
}
func Switch(x int) int {
	b := box{}
	switch b.add(x, double) {
	case 0:
		b.add(1, add(5))
	case 1, 2:
		return b.apply(x)
	}
	return b.apply(x) + b.n
}
func While(x int) int {
	b := box{n: 1}
	b.add(1, double)
	for b.bump() < x {
		x--
	}
	return b.apply(x) + b.n
}
func Last(x int) int {
	b := box{}
	if b.last == nil {
		x++
	}
	b.last = double
	if b.last != nil {
		x = b.last(x)
	}
	b.last = add(x)
	x += 5
	return b.last(x)
}
func Two(x int) int {
	a, b := &box{}, &box{}
	a.add(1, double)
	b.add(2, a.apply)
	return b.apply(x)
}
func TwoVars(x int) int {
	a := &box{}
	b := &box{}
	a.add(1, double)
	b.add(2, add(a.apply(x)))
	a.add(3, add(1))
	return b.apply(x)*10 + a.apply(x)
}
func Method(x int) int {
	a := &box{}
	a.add(1, double)
	fs := []op{a.apply, add(1)}
	a.add(3, add(1))
	return run(x, fs...)
}
func Closure(x int) int {
	a := &box{}
	a.add(1, double)
	total := 0
	a.add(1, func(y int) int { total += y; return total })
	r := a.apply(x)
	total *= 10
	r = a.apply(r)
	return r + total
}
func Loop(xs []int) int {
	sum := 0
	for i, x := range xs {
		b := box{n: i}
		b.add(x, add(i))
		if x > 3 {
			b.add(1, double)
		}
		sum += b.apply(x)
	}
	return sum
}
func Aliased(x int) int {
	fs := []op{double, add(1)}
	gs := fs
	gs[0] = add(7)
	return run(x, fs...)
}
func Reslice(x int) int {
	fs := []op{double, add(1), add(5)}
	return run(x, fs[1:]...) + run(x, fs[:1]...)
}
func Empty(x int) int {
	var fs []op
	for i := len(fs) - 1; i >= 0; i-- {
		x = fs[i](x)
	}
	for _, f := range fs {
		x = f(x)
	}
	m := map[int]op{}
	if f := m[x]; f != nil {
		return f(x)
	}
	return x + len(fs) + len(m)
}
func OutOfRange(x int, a bool) int {
	fs := []op{double}
	if a {
		fs = append(fs, add(1))
	}
	return fs[1](x)
}
func NilElement(x int, a bool) int {
	fs := []op{double}
	if a {
		fs = append(fs, nil)
	}
	for _, f := range fs {
		if f == nil {
			x += 100
			continue
		}
		x = f(x)
	}
	return x
}
func NilCall(x int, a bool) int {
	fs := []op{double}
	if a {
		fs = append(fs, nil)
	}
	return run(x, fs...)
}

type deco func(op) op

func times(n int) deco { return func(next op) op { return func(x int) int { return next(x) * n } } }
func plus(n int) deco  { return func(next op) op { return func(x int) int { return next(x + n) } } }

func Middleware(x int) int {
	ds := []deco{times(2), plus(3), times(x)}
	var h op = double
	for i := len(ds) - 1; i >= 0; i-- {
		h = ds[i](h)
	}
	return h(x)
}
func MiddlewareMaybe(x int, a bool) int {
	ds := []deco{times(2)}
	if a {
		ds = append(ds, plus(3))
	}
	var h op = double
	for i := len(ds) - 1; i >= 0; i-- {
		h = ds[i](h)
	}
	return h(x)
}
func wrap(h op, ds ...deco) op {
	for i := len(ds) - 1; i >= 0; i-- {
		h = ds[i](h)
	}
	return h
}
func MiddlewareCall(x int) int { return wrap(double, times(2), plus(3))(x) }

type stack struct{ ds []deco }

func (s *stack) use(d ...deco) { s.ds = append(s.ds, d...) }
func (s *stack) then(h op) op {
	for i := range s.ds {
		h = s.ds[len(s.ds)-1-i](h)
	}
	return h
}
func (s *stack) handle(h op, x int) int {
	for i := len(s.ds) - 1; i >= 0; i-- {
		h = s.ds[i](h)
	}
	return h(x)
}
func Stack(x int) int {
	s := &stack{}
	s.use(times(2), plus(1))
	s.use(times(5))
	return s.handle(double, x)
}
func StackThen(x int) int {
	s := &stack{}
	s.use(times(2), plus(1))
	return s.then(double)(x)
}
func Iterators(x int, a bool) int {
	fs := []op{double, add(3)}
	if a {
		fs = append(fs, add(4))
	}
	for i, f := range slices.Backward(fs) {
		x = f(x) - i
	}
	for f := range slices.Values(fs) {
		if x > 90 {
			break
		}
		x = f(x)
	}
	for i := range slices.All(fs) {
		x += i
	}
	rs := []rule{{name: "a", then: double}, {cost: 3, then: add(x)}}
	for _, r := range slices.Backward(rs) {
		x = r.then(x) + r.cost*len(r.name)
	}
	return x
}
func LabeledBack(x int, a bool) int {
	fs := []op{double, add(2), add(-9)}
	if a {
		fs = append(fs, double)
	}
	n := 0
outer:
	for i := len(fs) - 1; i >= 0; i-- {
		switch {
		case x > 30:
			break outer
		case x%3 == 0:
			x++
			continue outer
		}
		x = fs[i](x)
		n++
	}
rules:
	for _, r := range ruleTable {
		for range 2 {
			if r.when == nil {
				continue rules
			}
			if !r.when(x) {
				break rules
			}
			x = r.then(x)
		}
	}
	return x*10 + n
}
func Neighbors(x int) int {
	fs := []op{double, add(2), add(-9)}
	for i := range fs {
		if i > 0 && x > 5 {
			x = fs[i-1](x)
		}
		x = fs[i](x)
	}
	return x
}

func Default(name string, x int) int {
	f, ok := ops[name]
	if !ok {
		f = add(x)
		x = 7
	}
	return f(x)
}
func Pick(x int, a, b bool) int {
	var f op
	if a {
		f = double
	} else if b {
		n := x + 1
		f = func(y int) int { return n * y }
	}
	if f == nil {
		return -1
	}
	if x > 3 {
		f = add(x)
	}
	return f(x) + f(1)
}
func PickLoop(xs []int) int {
	sum := 0
	for _, x := range xs {
		f := add(1)
		if x > 3 {
			f = double
		}
		sum += f(x)
	}
	return sum
}
func PickWrap(x int, a, b bool) int {
	h := add(1)
	if a {
		h = times(3)(h)
	}
	if b {
		old := h
		h = func(y int) int { return old(y) - 1 }
	}
	return h(x)
}
func PickNil(x int, a bool) int {
	f := add(1)
	if a {
		f = nil
	}
	return f(x)
}
func PickOuter(xs []int) int {
	f := add(1)
	for _, x := range xs {
		if x > 3 {
			f = double
		}
	}
	return f(1)
}
func PickShared(x int, a bool) int {
	f := add(1)
	g := func(y int) int { return f(y) }
	if a {
		f = double
	}
	return g(x)
}
func PickInside(x int, a bool) int {
	f := add(1)
	n := 3
	if a {
		k := x
		f = func(y int) int { k += y; n++; return k }
	}
	return f(x) + f(x) + n
}
func PickSwitch(x int) (int, bool) {
	var f func(int, int) (int, bool)
	switch x % 4 {
	case 0:
		f = func(a, b int) (int, bool) { return a + b, true }
	case 1:
		f = func(a, b int) (int, bool) { return a - b, a > b }
	case 2:
		return 0, false
	default:
		f = func(a, b int) (int, bool) { return a / b, false }
	}
	return f(x, x-3)
}
