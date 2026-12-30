// Package extremes loops over maps in ways that give the same result for every
// order, or do not, and builds maps of pointers.
package extremes

import "math"

type header struct{ rev int64 }

type reply struct {
	head *header
	n    int
	name string
}

type replies map[string]*reply
type numbers map[string]int

func (s replies) first() int64 {
	ret := int64(math.MaxInt64 - 1)
	for _, r := range s {
		if rev := r.head.rev; rev < ret {
			ret = rev
		}
	}
	return ret
}

func (s replies) last() (last int) {
	for _, r := range s {
		if r == nil {
			continue
		}
		last = max(last, r.n)
	}
	return last
}

func (s replies) least() string {
	least := "~"
	for _, r := range s {
		if r.name <= least {
			least = r.name
		}
	}
	return least
}

func (s replies) count() (n, sum int) {
	for _, r := range s {
		if n++; r != nil {
			sum += r.n
		}
	}
	return n, sum
}

func (s replies) some() int {
	for _, r := range s {
		return r.n
	}
	return -1
}

func First(revs map[string]int64) int64 {
	s := make(replies)
	for k, r := range revs {
		s[k] = &reply{head: &header{r}}
	}
	return s.first()
}

func FirstNil(revs map[string]int64) int64 {
	s := make(replies)
	for k, r := range revs {
		if r == 0 {
			s[k] = &reply{}
			continue
		}
		s[k] = &reply{head: &header{r}}
	}
	return s.first()
}

func All(ns map[string]int, k string) (int, int, int, bool) {
	s := make(replies)
	for k, n := range ns {
		if n == 0 {
			s[k] = nil
			continue
		}
		s[k] = &reply{n: n, name: k}
	}
	n, sum := s.count()
	r, ok := s[k]
	return s.last(), n, sum, ok && r != nil
}

func Names(ns map[string]int) string {
	s := make(replies)
	for k, n := range ns {
		s[k] = &reply{n: n, name: k}
	}
	return s.least()
}

func Some(ns map[string]int) int {
	s := make(replies)
	for k, n := range ns {
		s[k] = &reply{n: n, name: k}
	}
	return s.some()
}

func Twice(ns map[string]int, k string) (int, int, string) {
	s := replies{}
	for k, n := range ns {
		s[k] = &reply{n: n, name: k}
	}
	delete(s, k)
	n, _ := s.count()
	return s.last(), n, s.least()
}

func One(k string, n int) (int, int, bool) {
	s := make(replies)
	r := &reply{n: n}
	s[k] = r
	s["b"] = r
	_, sum := s.count()
	return s["b"].n, sum, s["c"] == nil
}

func Changed(k string, n int) (int, int) {
	s := make(replies)
	r := &reply{n: n}
	s[k] = r
	r.n++
	return s[k].n, r.n
}

func ChangedInLoop(ns map[string]int, k string) int {
	s := make(replies)
	r := &reply{}
	for k, n := range ns {
		r.n += n
		s[k] = r
	}
	if s[k] == nil {
		return -1
	}
	return s[k].n
}

func ChangedBefore(ns map[string]int, k string) int {
	s := make(replies)
	for k, n := range ns {
		r := &reply{}
		r.n = n
		if n > 3 {
			r.n = 3
		}
		s[k] = r
	}
	if s[k] == nil {
		return -1
	}
	return s[k].n
}

func ChangedThrough(ns map[string]int, k string) int {
	s := make(replies)
	for k, n := range ns {
		s[k] = &reply{n: n}
	}
	if r := s[k]; r != nil {
		r.n++
	}
	if s[k] == nil {
		return -1
	}
	return s[k].n
}

func Copied(ns map[string]int, k string) (int, int) {
	s := make(replies)
	r := reply{n: 7}
	s[k] = &r
	c := *s[k]
	c.n = ns[k]
	return s[k].n, c.n
}

func Elements(ns []int, k string) int {
	s := make(replies)
	rs := make([]reply, len(ns))
	for i, n := range ns {
		rs[i].n = n
	}
	for i := range rs {
		s[k] = &rs[i]
	}
	if s[k] == nil {
		return -1
	}
	return s[k].n
}

// Numbers in maps that a function gets.

func (s numbers) least() int {
	least := 100
	for _, n := range s {
		if least > n {
			least = n
		}
	}
	return least
}

func (s numbers) greatest() int {
	greatest := math.MinInt
	for _, n := range s {
		if n >= greatest {
			greatest = n
		}
	}
	return greatest
}

func Both(s map[string]int) (int, int) { return numbers(s).least(), numbers(s).greatest() }

func Span(s numbers) (int, int, int) { return s.least(), s.greatest(), s.least() }

// own makes a map, because the comparison with Go has no order for one that a
// function gets.
func own(s numbers) numbers {
	out := numbers{}
	for k, n := range s {
		out[k] = n
	}
	return out
}

func Wrong(s numbers) (int, int) {
	last := 0
	for _, n := range own(s) {
		if n < last {
			last = n + 1
		}
	}
	return last, s.least()
}

func Crossed(s numbers) (int, int) {
	last := 50
	for _, n := range own(s) {
		if n < last {
			last = n
		}
		if n > last {
			last = n
		}
	}
	return last, s.least()
}

func Read(s numbers) (int, int) {
	last, sum := 50, 0
	for _, n := range own(s) {
		if n < last {
			last = n
		}
		sum += last
	}
	return sum, s.least()
}

func Stops(s numbers) (int, int) {
	last := 50
	for _, n := range own(s) {
		if n == 0 {
			break
		}
		last = min(last, n)
	}
	return last, s.least()
}

func StopsAt(s numbers) (int, int) {
	last := 50
	for _, n := range own(s) {
		if n > 2 {
			last = min(last, n)
			break
		}
	}
	return last, s.least()
}

func Swapped(s numbers) (int, int) {
	last := 50
	for _, n := range own(s) {
		if n < last {
			last = -n
		}
	}
	return last, s.least()
}

func Keys(s numbers) (string, string, int) {
	first, last := "~", ""
	for k := range s {
		first = min(k, first)
		if last < k {
			last = k
		}
	}
	return first, last, s.least()
}

func Floats(s map[string]float64) (float64, float64) {
	least := func() float64 {
		x := 1.5
		for _, v := range s {
			if v < x {
				x = v
			}
		}
		return x
	}
	return least(), least()
}

func Recovered(ns map[string]int) (n int) {
	s := make(replies)
	for k, n := range ns {
		if n == 0 {
			s[k] = nil
			continue
		}
		s[k] = &reply{n: n}
	}
	defer func() {
		if recover() != nil {
			n++
		}
	}()
	for _, r := range s {
		n += r.n
	}
	return n
}

func PanicsOrStops(ns map[string]int) bool {
	s := make(replies)
	for k, n := range ns {
		if n == 0 {
			s[k] = nil
			continue
		}
		s[k] = &reply{n: n}
	}
	for _, r := range s {
		if r.n > 3 {
			return true
		}
	}
	return false
}
