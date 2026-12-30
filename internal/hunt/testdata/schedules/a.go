// Package schedules has structs with a field for an interface, which code calls
// through the field or through the methods that the struct gets from it.
package schedules

import (
	"context"
	"errors"
)

type plan interface{ next(last int) int }

type every struct{ step int }

func (e *every) next(last int) int { return last + e.step }

type double struct{ min, max int }

func (d *double) next(last int) int { return last*2 + d.max - d.min }

type fixed int

func (f fixed) next(int) int { return int(f) }

// counting changes itself, so its calls have no model.
type counting struct{ n int }

func (c *counting) next(last int) int { c.n++; return last + c.n }

type job struct {
	plan
	ctx   context.Context
	name  string
	runs  []int
	limit *int
	hook  func(int)
	any   any
	start int
}

type spec struct{ step int }

var (
	errZero = errors.New("zero")
	errLow  = errors.New("low")
)

func (s spec) setup(j *job, _ *context.Context, _ int) error {
	if s.step == 0 {
		return errZero
	}
	if s.step < 0 {
		return errLow
	}
	j.plan = &every{step: s.step}
	return nil
}

type pair struct{ min, max int }

func (p pair) setup(j *job, _ *context.Context, _ int) error {
	if p.min >= p.max {
		return errLow
	}
	j.plan = &double{min: p.min, max: p.max}
	j.start = p.min
	return nil
}

type setter interface {
	setup(j *job, c *context.Context, now int) error
}

func A1(n, last int) int {
	j := &job{}
	if (spec{step: n}).setup(j, nil, last) != nil {
		return -1
	}
	return j.next(last)
}

func A2(n, last int) int {
	j := &job{}
	if err := (spec{step: n}).setup(j, nil, last); err != nil {
		return -1
	}
	return j.next(last) + j.start
}

// A3 calls the method although the field can be nil.
func A3(n, last int) int {
	j := &job{}
	_ = spec{step: n}.setup(j, nil, last)
	return j.next(last)
}

// A4 has two types on two paths.
func A4(n, m, last int) int {
	j := &job{name: "a"}
	var err error
	if n > m {
		err = spec{step: n}.setup(j, nil, last)
	} else {
		err = pair{min: n, max: m}.setup(j, nil, last)
	}
	if err != nil {
		return -1
	}
	return j.next(last)*3 + j.start
}

// A5 replaces the field.
func A5(n, m, last int) int {
	j := &job{}
	if (spec{step: n}).setup(j, nil, last) != nil {
		return -1
	}
	a := j.next(last)
	if (pair{min: n, max: m}).setup(j, nil, last) != nil {
		return a + j.next(last)
	}
	return a*7 + j.next(last)
}

// A6 changes the struct behind the interface through its other name.
func A6(n, last int) int {
	e := &every{step: n}
	j := job{plan: e}
	e.step++
	return j.next(last)
}

// A7 has two jobs with one plan.
func A7(n, last int) int {
	e := &every{step: n}
	j, k := job{plan: e}, job{plan: e}
	a := j.next(last)
	e.step = 5
	return a*7 + k.next(last)
}

func A8(n, last int) int {
	c := &counting{n: n}
	j := job{plan: c}
	return j.next(last)*7 + j.next(last)
}

func A9(n, last int) int {
	j := job{plan: fixed(n)}
	k := j
	k.plan = &every{step: 2}
	return j.next(last)*7 + k.next(last)
}

// A10 holds a job in a job.
func A10(n, last int) int {
	inner := &job{plan: &every{step: n}}
	outer := job{plan: inner}
	return outer.next(last)
}

func A11(n, last int) int {
	inner := job{plan: &every{step: n}}
	outer := job{plan: inner}
	inner.plan = fixed(1)
	return outer.next(last)
}

func A12(n, last int) int {
	inner := &job{plan: &every{step: n}}
	outer := job{plan: inner}
	inner.plan = fixed(1)
	return outer.next(last)
}

func A13(n int) bool {
	j := &job{}
	if n > 2 {
		j.plan = fixed(n)
	}
	return j.plan == nil
}

func A14(n, last int) int {
	j := &job{}
	if n > 2 {
		j.plan = fixed(n)
	}
	if j.plan != nil {
		return j.next(last)
	}
	return -last
}

func A15(n, last int) int {
	var e *every
	j := &job{plan: e}
	if j.plan == nil {
		return 1
	}
	return j.next(last) + n
}

func A16(n, last int) int {
	j := &job{plan: &every{step: n}}
	switch p := j.plan.(type) {
	case *every:
		return p.step
	case *double:
		return p.max
	case *job:
		return p.start
	}
	return j.next(last)
}

func (j *job) advance(last int) int {
	if j.plan == nil {
		return last
	}
	return j.next(last)
}

func A17(n, last int) int {
	j := &job{}
	if n%2 == 0 {
		j.plan = &every{step: n}
	}
	return j.advance(last)
}

func (j *job) use(p plan) *job { j.plan = p; return j }

func A18(n, last int) int {
	j := &job{}
	j.use(&every{step: n})
	return j.next(last)
}

func A19(n, last int) int {
	return new(job).use(&every{step: n}).use(fixed(3)).next(last)
}

func A20(n, last int) int {
	j := &job{}
	e := &every{step: n}
	j.use(e)
	e.step = 9
	return j.next(last)
}

// A21 runs the setup and reads a field that it sets in one expression.
func A21(n, m, last int) int {
	j := &job{}
	ok := j.start == 0 && (pair{min: n, max: m}).setup(j, nil, last) == nil
	if !ok {
		return j.start - 1
	}
	return j.next(last)
}

func (j *job) fill(n int) int { j.plan = &every{step: n}; j.start += n; return j.start }

// A22 reads j.start before and after a call in one expression.
func A22(n, last int) int {
	j := &job{start: 3}
	x := j.start + j.fill(n)
	return x*100 + j.next(last)
}

func A23(n, last int) int {
	j := &job{start: 3}
	x := j.fill(n) + j.start
	return x*100 + j.next(last)
}

func A24(n, last int) int {
	j := &job{start: 3}
	x := j.fill(n) - j.fill(last)
	return x*100 + j.next(last)
}

func A25(n, last int) int {
	j := job{}
	for i := range n & 3 {
		j.fill(i)
		last = j.next(last)
	}
	return last
}

func A26(n, last int) int {
	j := job{plan: fixed(4)}
	for i := range n & 3 {
		if i == 1 {
			j.plan = &every{step: n}
		}
		last += j.next(last)
	}
	return last
}

func A27(n, last int) int {
	jobs := []job{{plan: fixed(n)}, {plan: &every{step: n}}}
	sum := 0
	for _, j := range jobs {
		sum = sum*3 + j.next(last)
	}
	return sum
}

func A28(n, last int) int {
	jobs := map[string]*job{"a": {plan: fixed(n)}}
	jobs["a"].plan = &every{step: n}
	return jobs["a"].next(last)
}

func A29(n, last int) int {
	j := &job{}
	defer func() { j.plan = nil }()
	j.fill(n)
	return j.next(last)
}

func A30(n, last int) (out int) {
	j := &job{}
	defer func() { out += j.next(last) }()
	j.fill(n)
	return j.start
}

func A31(n, last int) int {
	j := &job{}
	set := func(k int) { j.plan = &every{step: k} }
	set(n)
	return j.next(last)
}

func A32(n, last int) int {
	j := &job{plan: fixed(n)}
	f := j.next
	j.plan = &every{step: n}
	return f(last)
}

func choose(n int) setter {
	if n > 5 {
		return spec{step: n}
	}
	return pair{min: n, max: 6}
}

func A33(n, last int) int {
	j := &job{}
	if choose(n).setup(j, nil, last) != nil {
		return -1
	}
	return j.next(last)
}

func swap(a, b *job) bool { a.plan, b.plan = b.plan, a.plan; return true }

func A34(n, last int) int {
	a, b := &job{plan: fixed(n)}, &job{plan: &every{step: n}}
	if swap(a, b) {
		return a.next(last)*7 + b.next(last)
	}
	return 0
}

func A35(n, last int) int {
	a := &job{plan: fixed(n)}
	if swap(a, a) {
		return a.next(last)
	}
	return 0
}

func A36(n, last int) int {
	a := &job{plan: fixed(n)}
	b := a
	if b.fill(n) > 3 {
		return a.next(last)
	}
	return b.next(last) * 3
}

func A37(n, last int) int {
	a := job{plan: fixed(n)}
	b := a
	if b.fill(n) > 3 {
		return a.next(last)
	}
	return b.next(last) * 3
}

func A38(n int, xs []int) int {
	j := &job{runs: xs}
	if (spec{step: n}).setup(j, nil, 0) != nil {
		return len(j.runs)
	}
	j.runs = append(j.runs, j.next(len(xs)))
	return j.runs[len(xs)]
}

func A39(n int, xs []int) int {
	j := &job{runs: xs[:0]}
	k := *j
	if j.fill(n) != 0 {
		j.runs = append(j.runs, j.next(1))
	}
	if k.fill(n+1) != 0 {
		k.runs = append(k.runs, k.next(1))
	}
	if len(j.runs) == 0 {
		return -1
	}
	return j.runs[0]
}

func A40(n, last int) int {
	x := n
	j := &job{limit: &x}
	if j.fill(n) > 2 {
		x = 4
	}
	return *j.limit + j.next(last)
}

// The interface methods are exported here, so the list of types is open.
type Pricer interface{ Price(n int) int }

type flat struct{ cents int }

func (f *flat) Price(int) int { return f.cents }

type per struct{ cents, free int }

func (p per) Price(n int) int { return p.cents * (n - p.free) }

type cart struct {
	Pricer
	n    int
	tags map[string]int
}

func (c *cart) pick(kind int) error {
	switch kind {
	case 0:
		c.Pricer = &flat{cents: 100}
	case 1:
		c.Pricer = per{cents: 7, free: 1}
	default:
		return errLow
	}
	return nil
}

func B1(kind, n int) int {
	c := &cart{n: n}
	if c.pick(kind&3) != nil {
		return -1
	}
	return c.Price(c.n)
}

func B2(kind, n int) int {
	c := &cart{n: n}
	c.pick(kind & 3)
	return c.Price(c.n)
}

func B3(kind, n int) int {
	c := &cart{n: n, tags: map[string]int{}}
	c.tags["a"] = n
	if err := c.pick(kind & 1); err != nil {
		return -1
	}
	c.tags["b"] = c.Price(2)
	return c.tags["a"]*10 + c.tags["b"]
}

func B4(p Pricer, n int) int {
	c := &cart{Pricer: p}
	return c.Price(n)
}

// wrapped holds the interface that it has itself.
type wrapped struct {
	Pricer
	off int
}

func (w wrapped) Price(n int) int { return w.Pricer.Price(n) - w.off }

func B5(n int) int { return wrapped{Pricer: &flat{cents: n}, off: 2}.Price(1) }
func B6(n int) int {
	return wrapped{Pricer: wrapped{Pricer: &flat{cents: n}, off: 2}, off: 3}.Price(1)
}

func B7(kind, n int) int {
	c := &cart{n: n}
	d := &cart{}
	if c.pick(kind&3) != nil || d.pick(n&3) != nil {
		return -1
	}
	return c.Price(4)*3 + d.Price(5)
}

func B8(kind, n int) int {
	c := &cart{}
	if n > 2 && c.pick(kind&3) != nil {
		return -1
	}
	return c.Price(4)
}

func B9(kind, n int) int {
	c := &cart{}
	for c.pick(kind&3) != nil {
		if kind++; n < 0 {
			return -2
		}
	}
	return c.Price(4)
}
