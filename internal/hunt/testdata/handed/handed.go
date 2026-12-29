// Package handed hands lists, maps and functions to code that Vergo does not know.
package handed

import (
	"context"
	"errors"
	"iter"
	"time"
)

type row struct {
	ID   int
	Name string
	Tags []string
}

type tx interface {
	Put(id int) error
	Rows() []int
}

type store interface {
	Save(xs []int) error
	SaveRow(r row) bool
	SavePtr(r *row) error
	SaveMap(m map[string]int) int
	Many(names []string, n ...int) int
	Each(f func(k string, v int) bool) error
	Walk(f func(r row))
	InTx(f func(t tx) error) error
	All() iter.Seq2[string, int]
	Keys() iter.Seq[int]
	List(xs []int) []int
	Num() int
}

var errNone = errors.New("none")

func SaveBuilt(s store, n int) (int, bool) {
	xs := []int{}
	for i := 0; i < n && i < 5; i++ {
		xs = append(xs, i*n)
	}
	k := len(xs)
	err := s.Save(xs)
	return k, err != nil
}

func SaveThenLen(s store, xs []int) int { ys := append([]int{}, xs...); _ = s.Save(ys); return len(ys) }

func SaveThenRead(s store, xs []int) int {
	ys := append([]int{7}, xs...)
	_ = s.Save(ys)
	return ys[0]
}

func SaveThenReturn(s store, xs []int) []int {
	ys := append([]int{7}, xs...)
	_ = s.Save(ys)
	return ys
}

func SaveArg(s store, xs []int) int {
	n := 0
	for _, x := range xs {
		n += x
	}
	_ = s.Save(xs)
	return n
}

func SaveArgThenSum(s store, xs []int) int {
	_ = s.Save(xs)
	n := 0
	for _, x := range xs {
		n += x
	}
	return n
}

func SaveAlias(s store, xs []int) int {
	ys := xs
	_ = s.Save(ys)
	if len(xs) > 0 {
		return xs[0]
	}
	return -1
}

func SavePart(s store, xs []int) int {
	if len(xs) < 3 {
		return 0
	}
	_ = s.Save(xs[:1])
	return xs[2]
}

func SaveTwice(s store, xs []int) int {
	_ = s.Save(xs)
	_ = s.Save(xs)
	return len(xs)
}

func SaveInLoop(s store, xs []int) int {
	n := 0
	for i := 0; i < 3 && i < len(xs); i++ {
		n += xs[i]
		_ = s.Save(xs)
	}
	return n
}

func SaveFresh(s store, xs []int) int {
	n := 0
	for _, x := range xs {
		one := []int{x, n}
		n += one[0] - one[1]
		_ = s.Save(one)
	}
	return n
}

func SaveListRow(s store, a string, n int) (bool, string) {
	r := row{ID: n, Name: a, Tags: []string{a, "x"}}
	ok := s.SaveRow(r)
	return ok, r.Name
}

func SaveListRowTags(s store, a string, n int) string {
	r := row{ID: n, Name: a, Tags: []string{a, "x"}}
	s.SaveRow(r)
	return r.Tags[0]
}

func SavePtrRow(s store, a string, n int) int {
	r := &row{ID: n, Name: a}
	if err := s.SavePtr(r); err != nil {
		return -1
	}
	return n
}

func SavePtrRowRead(s store, a string, n int) int {
	r := &row{ID: n, Name: a}
	_ = s.SavePtr(r)
	return r.ID
}

func SaveMap(s store, a string, n int) (int, int) {
	m := map[string]int{a: n, "b": 2}
	k := m[a]
	return s.SaveMap(m), k
}

func SaveMapRead(s store, a string, n int) int {
	m := map[string]int{a: n}
	s.SaveMap(m)
	return m[a]
}

func Spread(s store, a string, xs []int) int {
	return s.Many([]string{a, "z"}, xs...) + s.Many(nil) + s.Many(nil, 1, 2)
}

func Echo(s store, xs []int) int {
	n := 0
	for _, x := range s.List(xs) {
		n = n*3 + x
	}
	return n
}

func EchoTwice(s store) int {
	a := s.List(nil)
	b := s.List(a)
	return len(a) + len(b)
}

func Count(s store) (n int) {
	_ = s.Each(func(string, int) bool { n++; return true })
	return
}

func Total(s store, stop int) (n int, last string, err error) {
	err = s.Each(func(k string, v int) bool {
		if v > stop {
			return false
		}
		n = n*2 + v
		last = k
		return true
	})
	return n, last, err
}

func Collect(s store) ([]string, int) {
	var out []string
	sum := 0
	if err := s.Each(func(k string, v int) bool { out = append(out, k); sum += v; return true }); err != nil {
		return nil, -1
	}
	return out, sum
}

func Table(s store, k string) int {
	m := map[string]int{}
	_ = s.Each(func(k string, v int) bool { m[k] += v + 1; return true })
	return m[k]*10 + len(m)
}

func WalkRows(s store) (n int, names string) {
	s.Walk(func(r row) { n += r.ID + len(r.Tags); names += r.Name })
	return
}

func Update(s store, id int) (int, error) {
	n := 0
	err := s.InTx(func(t tx) error {
		if t == nil {
			return errNone
		}
		for _, r := range t.Rows() {
			if r == id {
				continue
			}
			if err := t.Put(r); err != nil {
				return err
			}
			n++
		}
		return nil
	})
	if err != nil {
		return 0, err
	}
	return n, nil
}

func UpdatePanics(s store, id int) error { return s.InTx(func(t tx) error { return t.Put(id) }) }

func Range(s store) (n int, k string) {
	for a, b := range s.All() {
		if b < 0 {
			continue
		}
		if b > 3 {
			k = a
			break
		}
		n = n*3 + b
	}
	return
}

func RangeReturn(s store, want int) (string, bool) {
	for a, b := range s.All() {
		if b == want {
			return a, true
		}
	}
	return "", false
}

func RangeKeys(s store) (out []int) {
	for k := range s.Keys() {
		out = append(out, k*2)
	}
	return
}

func RangeNested(s store) int {
	n := 0
outer:
	for k := range s.Keys() {
		for _, v := range s.All() {
			if v == k {
				continue outer
			}
			if v > 5 {
				break outer
			}
			n = n*2 + v
		}
		n += 100
	}
	return n
}

func RangeBare(s store) (n int) {
	for range s.Keys() {
		n++
	}
	return
}

func Named(s store, by int) int {
	n := 0
	add := func(_ string, v int) bool { n += v * by; return n < 50 }
	_ = s.Each(add)
	_ = s.Each(add)
	return n
}

type counter struct{ n, m int }

func (c *counter) add(_ string, v int) bool { c.n += v; c.m++; return true }

func Method(s store) (int, int) {
	c := &counter{m: 1}
	_ = s.Each(c.add)
	return c.n, c.m
}

func SaveInside(s store) int {
	xs := []int{1, 2}
	n := 0
	_ = s.Each(func(_ string, v int) bool { n += xs[0]; _ = s.Save(xs); return true })
	return n
}

func CaptureHanded(s store) int {
	xs := []int{1, 2}
	_ = s.Each(func(_ string, v int) bool { xs[0] += v; return true })
	return xs[0]
}

func DeferSave(s store, xs []int) int {
	defer s.Save(xs)
	n := 0
	for _, x := range xs {
		n += x
	}
	return n
}

func AskDone(ctx context.Context, s store) (int, error) {
	if err := ctx.Err(); err != nil {
		return -1, err
	}
	return s.Num(), nil
}

func SelectDone(ctx context.Context, s store) (int, error) {
	select {
	case <-ctx.Done():
		return -1, ctx.Err()
	default:
	}
	return s.Num(), ctx.Err()
}

func SelectLoop(ctx context.Context, xs []int) (n int, err error) {
	for _, x := range xs {
		select {
		case <-ctx.Done():
			return n, ctx.Err()
		default:
			n += x
		}
	}
	return n, nil
}

func SelectBreak(ctx context.Context, xs []int) (n int) {
	for _, x := range xs {
		select {
		case <-ctx.Done():
			n++
			break
		default:
			if x == 1 {
				break
			}
			n += x
		}
		n *= 2
	}
	return n
}

func Timeout(ctx context.Context, s store) (int, bool) {
	c, cancel := context.WithTimeout(ctx, time.Hour)
	defer cancel()
	if c.Err() != nil {
		return 0, true
	}
	return s.Num(), false
}

func Background(s store) int {
	ctx := context.Background()
	select {
	case <-ctx.Done():
		return -1
	default:
	}
	if ctx.Err() != nil {
		return -2
	}
	n, _ := AskDone(ctx, s)
	return n
}

// Wait gives the timer time enough, because Go can take either case if both are
// ready. The model allows both, but the hunt gives it only the answer of ctx.
func Wait(ctx context.Context, n int) bool {
	select {
	case <-ctx.Done():
		return false
	case <-time.After(50 * time.Millisecond):
		return true
	}
}

func MapLoopSave(s store, m map[string]int) int {
	n := 0
	for _, v := range m {
		n += v
		s.SaveMap(m)
	}
	return n
}

func MapLoopOther(s store, m map[string]int) int {
	n := 0
	for k, v := range m {
		n += v
		s.SaveMap(map[string]int{k: v})
	}
	return n
}

func MapAfter(s store, m map[string]int) int {
	n := len(m)
	s.SaveMap(m)
	return n + len(m)
}

func Batches(s store, xs []int) (sent int) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) == 2 {
			if err := s.Save(batch); err != nil {
				return sent
			}
			sent += len(batch)
			batch = nil
		}
	}
	if len(batch) > 0 && s.Save(batch) == nil {
		sent += len(batch)
	}
	return sent
}

func BatchesReuse(s store, xs []int) (sent int) {
	batch := make([]int, 0, 4)
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) == 2 {
			_ = s.Save(batch)
			sent += batch[0]
			batch = batch[:0]
		}
	}
	return sent + len(batch)
}

func Chunks(s store, xs []int, size int) (n int) {
	if size <= 0 {
		return -1
	}
	for len(xs) > 0 {
		k := min(size, len(xs))
		if s.Save(xs[:k]) != nil {
			break
		}
		xs = xs[k:]
		n++
	}
	return n
}

func TagsThenField(s store, r row) (string, int) {
	r.Tags = append([]string{"new"}, r.Name)
	s.SaveRow(r)
	r.ID++
	return r.Name, r.ID
}

func TagsHandled(s store, r row) int {
	t := r
	s.SaveRow(t)
	return len(r.Tags) + t.ID
}

func TagsRead(s store, r row) string {
	t := r
	s.SaveRow(t)
	if len(r.Tags) == 0 {
		return ""
	}
	return r.Tags[0]
}

func PtrThenOther(s store, a, b string) string {
	x, y := &row{Name: a}, &row{Name: b}
	_ = s.SavePtr(x)
	return y.Name
}

func PtrPhi(s store, a, b string, c bool) string {
	x, y := &row{Name: a}, &row{Name: b}
	z := x
	if c {
		z = y
	}
	_ = s.SavePtr(x)
	return z.Name
}

type closer interface{ Close() error }

// CloseIt asks for a method that the driver does not have.
func CloseIt(s store, n int) (int, int) {
	if c, ok := s.(closer); ok {
		if c.Close() != nil {
			return -1, n
		}
		return 1, s.Num()
	}
	return 0, s.Num() + n
}

type key string

// Who asks a context for a value. The hunt could not answer that at first.
func Who(ctx context.Context, name string) (string, bool) {
	if v, ok := ctx.Value(key("user")).(string); ok {
		return v, true
	}
	return name, false
}
