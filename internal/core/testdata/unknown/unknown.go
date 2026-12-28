// Package unknown has functions that call code from outside.
package unknown

import (
	"errors"
	"time"
)

type Item struct {
	Name string
	N    int32
}

type Store interface {
	Get(id int) (int, error)
	Item(id int) Item
	Find(id int) *Item
	Log(text string)
	Raw() []byte
	Fill(x *Item) error
	Send(xs []int) error
	Map(m map[string]int)
	Each(f func(int))
	Self() Store
	Use(t Thing)
	Report(err error)
	All() []Item
	Rows() [][]int
	Table() map[string]int
	Any() any
}

// ErrMissing is what a Store returns for an item that it does not have.
var ErrMissing = errors.New("missing")

type Thing interface{ Do() }

type Box struct{ N int }

func (b *Box) Do() { b.N++ }

type Num int

func (Num) Do() {}

type Failure struct{ N int }

func (e *Failure) Error() string { return "failure" }

func Fetch(s Store, id int) (int, error) {
	n, err := s.Get(id)
	if err != nil {
		return 0, err
	}
	s.Log("read")
	return n + 1, nil
}

func Twice(s Store, id int) int {
	a, _ := Fetch(s, id)
	b, _ := Fetch(s, id)
	return a - b
}

func Retry(s Store, id, times int) (int, error) {
	for i := 0; i < times; i++ {
		if n, err := s.Get(id + i); err == nil {
			return n, nil
		}
	}
	return -1, errors.New("gave up")
}

func Sum(s Store, times int) int {
	n := 0
	for i := 0; i < times; i++ {
		a, _ := Fetch(s, i)
		b, _ := Retry(s, i, 3)
		n = n*3 + a - b
	}
	return n
}

func ItemSize(s Store, id int) int {
	x := s.Item(id)
	return len(x.Name) + int(x.N)
}

func Named(s Store, id int) string {
	if x := s.Find(id); x != nil {
		return x.Name
	}
	return "none"
}

func FindTwice(s Store, id int) int32 {
	if s.Find(id) == nil {
		return 0
	}
	return s.Find(id).N
}

type Meter struct {
	Read func(int) int
	Last int
}

func (m *Meter) Next() int {
	n := m.Read(m.Last)
	old := m.Last
	m.Last = n
	return n - old
}

func (m *Meter) Both() int { return m.Next()*2 + m.Next() }

func Apply(f func(int) int, x int) int { return f(f(x)) }

func Empty() int {
	var m Meter
	return m.Next()
}

func Missing(s Store, id int) bool {
	_, err := s.Get(id)
	return errors.Is(err, ErrMissing)
}

func UseNum(s Store, t Thing) int {
	n, ok := t.(Num)
	if ok {
		s.Use(t)
	}
	return int(n)
}

func Expired(t time.Time) bool       { return time.Now().After(t) }
func Age(t time.Time) time.Duration  { return time.Since(t) }
func Left(t time.Time) time.Duration { return time.Until(t) }
func Plain(n int) int                { return n + 1 }
func HasStore(s Store, n int) bool   { return n > 0 }

// Fill hands over a new struct and does not look at it again.
func Fill(s Store) error { var x Item; return s.Fill(&x) }

func Raw(s Store) int { return len(s.Raw()) }

func Self(s Store) int { n, _ := s.Self().Get(1); return n }

func Largest(s Store) int32 {
	n := int32(0)
	for _, x := range s.All() {
		n = max(n, x.N)
	}
	return n
}

// The code itself puts a value of a known type beside one that it does not know.
type Counter interface{ Count() int }

func (n Num) Count() int { return int(n) }

func Both(c Counter) int {
	n := 0
	for _, x := range []Counter{Num(1), c} {
		if x != nil {
			n += x.Count()
		}
	}
	return n
}

// No model.
func Rows(s Store) int  { return len(s.Rows()) }
func Table(s Store) int { return len(s.Table()) }
func Any(s Store) bool  { return s.Any() == nil }
func Change(s Store) int {
	xs := s.Raw()
	if len(xs) == 0 {
		return 0
	}
	xs[0] = 1
	return int(s.Raw()[0])
}
func Extend(s Store) []byte   { return append(s.Raw(), 1) }
func Write(s Store, xs []int) { xs[0], _ = s.Get(1) }
func Go(s Store)              { go s.Log("x") }
func Defer(s Store) int       { defer s.Log("x"); return 1 }

// Send, Map and Each hand over something that they do not look at again.
func Send(s Store) error { return s.Send([]int{1}) }
func Map(s Store)        { s.Map(map[string]int{"a": 1}) }
func Each(s Store) (n int) {
	s.Each(func(x int) { n += min(max(x, 0), 1) })
	return n
}

// Resend and Remap look at it again.
func Resend(s Store, xs []int) int {
	if len(xs) == 0 || s.Send(xs) != nil {
		return 0
	}
	return xs[0]
}
func Remap(s Store, m map[string]int) int { s.Map(m); return m["a"] }

// The code from outside could change what the interface leads to.
func UseBox(s Store, t Thing) int {
	b, ok := t.(*Box)
	if !ok || b == nil {
		return 0
	}
	s.Use(t)
	return b.N
}

func ReportFailure(s Store, err error) int {
	var f *Failure
	if !errors.As(err, &f) || f == nil {
		return 0
	}
	s.Report(err)
	return f.N
}
