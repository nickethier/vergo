package registries

// Methods that return their receiver, methods that return functions, and
// functions that change a parameter with functions.

type pipe struct {
	steps []deco
	calls int
}

func newPipe() *pipe               { return &pipe{} }
func (p *pipe) use(d deco) *pipe   { p.steps = append(p.steps, d); return p }
func (p *pipe) at(n int) *pipe     { p.calls = n; return p }
func (p *pipe) twice(d deco) *pipe { p.use(d).use(d); return p }
func (p *pipe) size() int          { return len(p.steps) + p.calls }
func (p *pipe) wrap(f op) op {
	for i := len(p.steps) - 1; i >= 0; i-- {
		f = p.steps[i](f)
	}
	return f
}
func (p *pipe) count(f op) op {
	for i := len(p.steps) - 1; i >= 0; i-- {
		f = p.steps[i](f)
		p.calls++
	}
	return f
}

func Pipe(x int) int { p := newPipe().use(times(3)).use(plus(x)); return p.wrap(double)(x) }
func PipeCounts(x int) int {
	p := &pipe{}
	p.use(plus(9)).use(plus(1))
	f := p.count(double)
	return f(x) + p.calls
}
func PipeMaybe(x int, a bool) int {
	p := newPipe()
	if a {
		p.use(plus(3)).at(7)
	}
	p.twice(times(4))
	return p.wrap(double)(x)*10 + p.size()
}
func PipeLoop(xs []int) int {
	p := newPipe()
	sum := 0
	p.use(plus(1))
	for _, x := range xs {
		sum += p.at(x).size() * 3
	}
	return sum + p.wrap(double)(2)
}
func PipeReturn(x int) int {
	p := (&pipe{}).use(plus(x))
	return p.at(p.calls + 1).twice(times(2)).size()
}

func defaulted(x int, f op) int {
	if x > 3 {
		f = double
	}
	return f(x)
}
func grown(x int, fs ...op) int {
	if x > 3 {
		fs = append(fs, add(x))
	}
	x = 1
	return run(x, fs...) + len(fs)
}
func choose(f op, n int) op {
	if n > 2 {
		f = add(n)
	} else if n < -4 {
		f = nil
	}
	return f
}
func ParameterDefault(x, y int) int { return defaulted(x, add(y)) + defaulted(y, double) }
func ParameterGrown(x, y int) int   { return grown(x, add(y))*100 + grown(y) }
func ParameterChosen(x, y int) int {
	f := choose(double, x)
	g := choose(add(y), y)
	return f(x)*10 + g(1)
}
func ParameterLiteral(x int) int {
	g := func(f op, n int) op {
		if n > 2 {
			f = add(n)
		}
		return f
	}
	return g(double, x)(x)
}

// Refused: a struct without a name, a second name for it, or a change beside what depends on it.
func PipeSize(x int) int { return newPipe().use(times(3)).at(x).size() }
func PipeKept(x int) int {
	p := newPipe()
	q := p.use(plus(x))
	p.use(plus(2))
	return q.wrap(double)(x)
}
func PipeOrder(x int) int {
	p := newPipe()
	return p.use(plus(x)).size()*10 + p.use(plus(1)).size()
}
func PipeBranch(x int) int {
	p := newPipe().use(plus(x))
	if x > 3 && p.use(plus(5)).size() > 1 {
		return 1
	}
	return p.size()
}
func ParameterRoom(x, y int) int {
	fs := []op{add(y)}
	fs = append(fs, add(1))
	fs = append(fs, add(1))
	a := append(fs, double)
	return grown(x, fs...) + run(x, a...)
}

// The function that a method or a constructor gets keeps the variable as it was.
func newPipeWith(d deco) *pipe { return &pipe{steps: []deco{d}} }

type holder struct {
	f  op
	by map[string]op
	fs []op
}

func newHolder(f op) *holder              { return &holder{f: f, by: map[string]op{}} }
func (h *holder) set(f op)                { h.f = f }
func (h *holder) on(k string, f op)       { h.by[k] = f }
func (h *holder) add(f op)                { h.fs = append(h.fs, f) }
func (h *holder) wrapped(d deco) op       { return d(h.f) }
func (h *holder) run(k string, x int) int { return run(h.f(x), h.fs...)*100 + h.by[k](x) }

func KeepsOld(x, y int, a bool) int {
	h := newHolder(add(y))
	y++
	h.on("a", add(y))
	h.add(add(y))
	y += 2
	if a {
		h.add(add(y))
		h.set(times(y)(double))
	}
	y = 9
	return h.run("a", x) + y
}
func KeepsOldPipe(x, y int) int {
	p := newPipeWith(plus(y))
	y++
	p.use(times(y))
	y = 0
	return p.wrap(double)(x) + y
}
func KeepsOldMade(x, y int) int {
	h := newHolder(add(y))
	y = 5
	f := h.wrapped(plus(y))
	y = 100
	g := choose(add(y), 1)
	y = 7
	return f(x)*10 + g(y)
}
func KeepsOldParameter(x, y int) int {
	f := passed(x, add(y))
	y = 1
	return f + y
}
func passed(x int, f op) int {
	h := newHolder(f)
	f = double
	x++
	h.add(add(x))
	x = 0
	return h.f(1)*10 + h.fs[0](x) + f(3)
}

// A literal that a struct keeps shares the variables around it.
func KeepsShared(x, y int, a bool) int {
	h := newHolder(func(v int) int { return v + y })
	h.add(func(v int) int { return v * y })
	y++
	h.on("a", func(v int) int { return y - v })
	if a {
		h.add(func(v int) int { return v - y })
		h.set(func(v int) int { return y - v })
	}
	p := newPipe().use(func(next op) op { return func(v int) int { return next(v) + y } })
	p.use(func(next op) op { return func(v int) int { return next(v) * y } })
	y = x + 3
	z := h.run("a", x)
	f := p.wrap(double)
	y--
	z = z*10 + f(x)
	return z*2 + y
}
func SharedRead(x, y int) int {
	h := newHolder(double)
	f := h.wrapped(func(next op) op { return func(v int) int { return next(v) + y } })
	y = 5
	return f(x)
}
func SharedMethod(x, y int) int {
	h := newHolder(func(v int) int { return v + y })
	y++
	x = h.run2(x)
	y = 7
	return h.run2(x)*10 + 1
}
func (h *holder) run2(x int) int { return h.f(x) }
func SharedMaybe(x, y int, a bool) int {
	h := newHolder(double)
	if a {
		h.set(func(v int) int { return y - v })
	}
	y = 3
	return h.run2(x)
}
func SharedWrap(x, y int) int {
	p := newPipe().use(func(next op) op { return func(v int) int { return next(v) + y } })
	y = 3
	f := p.wrap(double)
	y = x
	return f(5)
}
