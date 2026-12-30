// Package schedules has code as in a scheduler and in a library for messages:
// jobs that hold an interface, functions that return lists of functions, helpers
// that change a list, long rows of branches and chained calls.
package schedules

import (
	"errors"
	"slices"
)

// A job gets its method next from the plan that it holds.

type plan interface{ next(last int) int }

type every struct{ step int }

func (e *every) next(last int) int { return last + e.step }

type backoff struct{ first, limit int }

func (b *backoff) next(last int) int { return last + min(max(last, b.first), b.limit) }

type job struct {
	plan
	name  string
	start int
}

var (
	errStep  = errors.New("the step is not positive")
	errLimit = errors.New("the limit is too low")
)

type interval struct{ step int }

func (i interval) setup(j *job) error {
	if i.step <= 0 {
		return errStep
	}
	j.plan = &every{step: i.step}
	return nil
}

type growing struct{ first, limit int }

func (g growing) setup(j *job) error {
	if g.first >= g.limit {
		return errLimit
	}
	j.plan = &backoff{first: g.first, limit: g.limit}
	j.start = g.first
	return nil
}

// NextRun returns when a job with a fixed step runs again, or -1.
func NextRun(step, last int) int {
	j := &job{}
	if (interval{step: step}).setup(j) != nil {
		return -1
	}
	return j.next(last)
}

// NextOf has another plan on each of two paths.
func NextOf(grows bool, step, limit, last int) (next, start int) {
	j := &job{name: "backup"}
	var err error
	if grows {
		err = growing{first: step, limit: limit}.setup(j)
	} else {
		err = interval{step: step}.setup(j)
	}
	if err != nil {
		return -1, 0
	}
	return j.next(last), j.start
}

// These call a function that returns a list of functions.

type clock func() (hour, minute int)

func at(hour, minute int) clock { return func() (int, int) { return hour, minute } }

func daily(first clock, more ...clock) func() []clock {
	return func() []clock { return append([]clock{first}, more...) }
}

// Minutes adds up the minutes of the day at which a job runs.
func Minutes(hour, minute int) (sum, runs int) {
	for _, c := range daily(at(hour, minute), at(12, 30))() {
		h, m := c()
		sum += h*60 + m
		runs++
	}
	return sum, runs
}

// Reminders extends two lists from one function. Each call makes a new list.
func Reminders(minute int) (int, int) {
	times := daily(at(1, minute), at(2, 0))
	early := times()
	late := times()
	early = append(early, at(3, 0))
	late = append(late, at(4, 0))
	h, _ := early[2]()
	k, _ := late[2]()
	return h, k
}

func counters() []func() int {
	n := 0
	return []func() int{
		func() int { n++; return n },
		func() int { n += 10; return n },
	}
}

// Counted runs functions that share a counter. Each call of counters makes a new
// one.
func Counted() int {
	sum := 0
	first := counters()
	second := counters()
	for _, f := range first {
		sum = sum*100 + f()
	}
	for _, f := range second {
		sum = sum*100 + f()
	}
	return sum
}

type check struct {
	name string
	ok   func(size, tries int) bool
}

func checks(limit int) []check {
	return []check{
		{"size", func(size, _ int) bool { return size > 0 && size <= limit }},
		{"tries", func(size, tries int) bool { return tries < 5 || size == 1 }},
	}
}

// FirstProblem returns the name of the first check that fails.
func FirstProblem(size, tries, limit int) string {
	for _, c := range checks(limit) {
		if !c.ok(size, tries) {
			return c.name
		}
	}
	return ""
}

func inOrder(a, b, c int) []int {
	if a > b {
		a, b = b, a
	}
	return []int{a, b, c}
}

// PlaceOf reads an element of a list that a call with three arguments returns.
func PlaceOf(a, b, c, i int) int { return inOrder(a, b, c)[i] }

// These use helpers that change a list of their caller.

func insertAt(xs []int, i, x int) []int {
	xs = append(xs, 0)
	copy(xs[i+1:], xs[i:])
	xs[i] = x
	return xs
}

func insertSorted(xs []int, x int) []int {
	i := 0
	for i < len(xs) && xs[i] < x {
		i++
	}
	return insertAt(xs, i, x)
}

// Sorted puts one number after the other at its place.
func Sorted(xs []int) []int {
	var out []int
	for _, x := range xs {
		out = insertSorted(out, x)
	}
	return out
}

// Joined fills a new list from two others.
func Joined(a, b []int) []int {
	out := make([]int, len(a)+len(b))
	copy(out[copy(out, a):], b)
	return out
}

// KeyRange returns the first key and the end of a range of keys with a prefix. The
// end \x00 stands for all keys, so the range then ends after the prefix.
func KeyRange(prefix string, key, end []byte) (from, to []byte) {
	from = make([]byte, len(prefix)+len(key))
	copy(from[copy(from, prefix):], key)
	if len(end) == 1 && end[0] == 0 {
		to = make([]byte, len(prefix))
		copy(to, prefix)
		for i := len(to) - 1; i >= 0; i-- {
			if to[i]++; to[i] != 0 {
				return from, to
			}
		}
		return from, []byte{0}
	}
	if len(end) > 0 {
		to = make([]byte, len(prefix)+len(end))
		copy(to[copy(to, prefix):], end)
	}
	return from, to
}

// Without closes the gap each time that it removes a number.
func Without(xs []int, x int) []int {
	out := slices.Clone(xs)
	for i := 0; i < len(out); {
		if out[i] == x {
			copy(out[i:], out[i+1:])
			out = out[:len(out)-1]
			continue
		}
		i++
	}
	return out
}

// SortedFrom sorts the end of a list.
func SortedFrom(xs []int, i int) []int {
	out := append(slices.Clone(xs), 5, 4)
	slices.Sort(out[i:])
	return out
}

func raise(xs []int) {
	for i := range xs {
		xs[i]++
	}
}

// Raised changes the list of a named result.
func Raised(xs []int, limit int) (out []int, err error) {
	if len(xs) > limit {
		err = errLimit
		return
	}
	out = slices.Clone(xs)
	raise(out)
	return
}

// These have many branches in a row. The code after a branch gets a function of its
// own in the model.

// RecordTypes reads the types of records from groups of a window, a length and
// that many bytes. Each bit of a byte stands for one type. A group has at most 32
// bytes, and the last one is not zero.
func RecordTypes(msg []byte) ([]uint16, bool) {
	var types []uint16
	last := -1
	for off := 0; off < len(msg); {
		if off+2 > len(msg) {
			return types, false
		}
		window, length := int(msg[off]), int(msg[off+1])
		off += 2
		if window <= last || length == 0 || off+length > len(msg) {
			return types, false
		}
		used, long := 0, false
		for i, b := range msg[off : off+length] {
			base := uint16(window*256 + i*8)
			if b&0x80 != 0 {
				types = append(types, base)
			}
			if b&0x40 != 0 {
				types = append(types, base+1)
			}
			if b&0x20 != 0 {
				types = append(types, base+2)
			}
			if b&0x10 != 0 {
				types = append(types, base+3)
			}
			if b&0x08 != 0 {
				types = append(types, base+4)
			}
			if b&0x04 != 0 {
				types = append(types, base+5)
			}
			if b&0x02 != 0 {
				types = append(types, base+6)
			}
			if b&0x01 != 0 {
				types = append(types, base+7)
			}
			if b != 0 {
				used = i + 1
			}
			if i >= 32 {
				long = true
			}
		}
		if long || used != length {
			return types, false
		}
		off += length
		last = window
	}
	return types, true
}

// Surcharge adds up what a parcel costs beside its weight. Each bit of the options
// stands for one service, and some depend on the price so far.
func Surcharge(options, cents int) (total, services int) {
	total = cents
	if options&1 != 0 {
		total += 150
		services++
	}
	if options&2 != 0 {
		total += total / 10
		services++
	}
	if options&4 != 0 {
		total += 80
		services++
	}
	if options&8 != 0 {
		total += 400
		services++
	}
	if options&16 != 0 && services < 3 {
		total += 120
	}
	if options&32 != 0 {
		total += 90
		services++
	}
	if options&64 != 0 {
		total = max(total, 1000)
	}
	if options&128 != 0 {
		total += 300
		services++
	}
	if options&256 != 0 {
		total += 600
		services++
	}
	if options&512 != 0 && total > 2000 {
		total -= 200
	}
	if options&1024 != 0 {
		total += 350
		services++
	}
	if options&2048 != 0 {
		total += services * 10
	}
	return total, services
}

// These pass on a pointer to a struct that they made.

type header struct {
	id     int
	answer bool
	code   int
}

type message struct {
	header
	questions []string
	notes     []int
}

func (m *message) reply(to *message) *message {
	m.id = to.id
	m.answer = true
	if m.code == 0 {
		m.code = to.code
	}
	if len(to.questions) > 0 {
		m.questions = []string{to.questions[0]}
	}
	return m
}

func (m *message) note(n int) *message { m.notes = append(m.notes, n); return m }

func newMessage(id int) *message { return &message{header: header{id: id}} }

// Answered returns what an answer has from its question.
func Answered(id, code int, names []string) (int, int, []string) {
	q := &message{header: header{id: id, code: code}}
	for _, name := range names {
		q.questions = append(q.questions, name)
	}
	m := new(message).reply(q)
	return m.id, m.code, m.questions
}

// SameMessage changes one message through two names.
func SameMessage(id, code int) (int, int) {
	m := new(message)
	r := m.reply(newMessage(id))
	r.id++
	m.code = code
	return m.id, r.code
}

// parse returns the same message from each of its return statements.
func parse(id, size int) *message {
	m := new(message)
	if size < 0 {
		return m.note(-1)
	}
	m.id = id
	for i := range 3 {
		if i == size {
			return m.note(i)
		}
		m.notes = append(m.notes, i*10)
	}
	r := m
	return r.note(size)
}

// Parsed changes the message of parse in a chain, and then reads it by its first name.
func Parsed(id, size int) (int, []int) {
	m := parse(id, size)
	m.reply(newMessage(id + 2)).note(7)
	return m.id, m.notes
}
