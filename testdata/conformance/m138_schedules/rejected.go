package schedules

import (
	"cmp"
	"slices"
)

// SharedPlan has two jobs with one plan. A change of the plan shows in both.
func SharedPlan(step, last int) int {
	e := &every{step: step}
	a, b := job{plan: e}, job{plan: e}
	first := a.next(last)
	e.step = 5
	return first*10 + b.next(last)
}

// Nested has a job as the plan of a job.
func Nested(step, last int) int {
	inner := &job{plan: &every{step: step}}
	outer := job{plan: inner}
	return outer.next(last)
}

func (j *job) begin(step int) int {
	j.plan = &every{step: step}
	j.start += step
	return j.start
}

// BesideCall reads a field beside a call that changes it. Go does not say which
// is first.
func BesideCall(step int) int {
	j := &job{start: 3}
	return j.start*10 + j.begin(step)
}

func roomy(minute int) []clock {
	list := []clock{at(1, minute), at(2, minute)}
	return append(list, at(3, minute)) // It has room for a fourth.
}

// SecondAppend extends one list twice. The second time overwrites the element
// that the first one added.
func SecondAppend(minute int) int {
	times := roomy(minute)
	a := append(times, at(4, 0))
	b := append(times, at(5, 0))
	h, _ := a[3]()
	k, _ := b[3]()
	return h*10 + k
}

func keep(all ...clock) func() []clock { return func() []clock { return all } }

// ChangedLater changes a list after a function got it.
func ChangedLater(minute int) int {
	list := []clock{at(1, minute), at(2, minute)}
	times := keep(list...)
	list[0] = at(9, minute)
	h, _ := times()[0]()
	return h
}

func order(xs []int) []int { slices.Sort(xs); return xs }

// AlreadyFirst reads an element beside a call that moves it.
func AlreadyFirst(x int) bool {
	xs := []int{x, 1}
	return xs[0] == order(xs)[0]
}

// SortSees sorts with a comparison that reads the list, whose elements move.
func SortSees(xs []int) []int {
	out := append(slices.Clone(xs), 5, 4)
	slices.SortFunc(out[1:], func(a, b int) int { return cmp.Compare(a%out[1], b%out[1]) })
	return out
}

func setAll(xs []int, f func(i int) int) {
	for i := range xs {
		xs[i] = f(i)
	}
}

// SetBySelf passes a part of a list and a function that reads the whole list.
func SetBySelf(x int) int {
	xs := []int{x, 5, 4}
	setAll(xs[1:], func(i int) int { return xs[i] + 1 })
	return xs[2]
}

// SharedRoom extends one list for two results, so the second append can overwrite
// the element of the first.
func SharedRoom(x int) ([]int, []int) {
	base := append(make([]int, 0, 8), 1, 2)
	a, b := base, base
	if x&1 != 0 {
		a = append(base, 10)
	}
	if x&2 != 0 {
		b = append(base, 20)
	}
	if x&4 != 0 {
		a = append(base, 30)
	}
	if x&8 != 0 {
		b = append(base, 40)
	}
	return a, b
}

func (m *message) share(from *message) *message { m.notes = from.notes; return m }

// SharedNotes extends the notes of two messages that have one list.
func SharedNotes(a, b int) int {
	m := &message{notes: make([]int, 0, 4)}
	r := new(message).share(m)
	m.note(a)
	r.note(b)
	return m.notes[0]
}

func (m *message) found(id int) *message {
	if id < 0 {
		return nil
	}
	m.id = id
	return m
}

// MaybeNil gets its own pointer back, or none.
func MaybeNil(id int) int {
	m := newMessage(1)
	r := m.found(id)
	if r == nil {
		return -1
	}
	r.id++
	return m.id
}
