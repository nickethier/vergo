// Package outside has functions that use slices and interfaces which they get
// from code that Vergo does not know.
package outside

import (
	"errors"
	"strconv"
)

type item struct {
	N    int
	Name string
}

type page struct {
	Items []item
	Next  int
	Tags  []string
}

type source interface {
	Ints(at int) []int
	More() []int
	Bytes() []byte
	Names() ([]string, error)
	Items() []item
	Pointers() []*item
	One() *item
	Page() page
	Self() source
	Sources() []source
	Lookup(name string) (source, bool)
	Count() int
	Rows() [][]int
}

func First(s source) int {
	xs := s.Ints(0)
	if len(xs) == 0 {
		return -1
	}
	return xs[0]
}

func Unchecked(s source, i int) int { return s.Ints(0)[i] }

func Sum(s source) int {
	n := 0
	for i, x := range s.Ints(0) {
		n += x * (i + 1)
	}
	return n
}

func Longest(s source) (string, bool) {
	names, err := s.Names()
	if err != nil {
		return "", false
	}
	out := ""
	for _, x := range names {
		if len(x) > len(out) {
			out = x
		}
	}
	return out, true
}

func Write(s source) int {
	xs := s.Ints(0)
	if len(xs) == 0 {
		return 0
	}
	xs[0] += 5
	return s.Ints(0)[0] + xs[0]
}

func WritePart(s source) int {
	xs := s.Page().Items
	if len(xs) == 0 {
		return 0
	}
	xs[0].N++
	return s.Page().Items[0].N
}

func Append(s source, x int) (int, int) {
	xs := append(s.Ints(0), x)
	ys := s.More()
	return len(xs), len(ys[:cap(ys)]) + sum(ys)
}

func AppendCut(s source, x int) int {
	xs := s.Ints(0)
	if len(xs) < 2 {
		return 0
	}
	ys := append(xs[:1], x)
	return xs[1] + ys[1]
}

func AppendCopy(s source, x int) (int, int) {
	xs := append([]int(nil), s.Ints(0)...)
	xs = append(xs, x)
	xs[0]++
	return sum(xs), sum(s.Ints(0))
}

func sum(xs []int) int {
	n := 0
	for _, x := range xs {
		n += x
	}
	return n
}

func Copy(s source) (int, int) {
	xs := make([]int, 3)
	n := copy(xs, s.Ints(0))
	xs[0]++
	return n, sum(xs)*100 + sum(s.Ints(0))
}

// Cut stays inside the length. Go also allows more, up to the capacity, see the
// assumption slice_bounds.
func Cut(s source, i, j int) []int {
	xs := s.Ints(0)
	if j > len(xs) {
		j = len(xs)
	}
	return xs[i:j]
}

func Tail(s source) int {
	n := 0
	for xs := s.Ints(0); len(xs) > 1; xs = xs[1:] {
		n = n*2 + xs[0] - xs[1]
	}
	return n
}

func Text(s source) string { return string(s.Bytes()) + "!" }

func Weigh(s source) int {
	n := 0
	for _, x := range s.Items() {
		n += x.N*3 + len(x.Name)
	}
	return n
}

func ItemName(s source, i int) string {
	xs := s.Items()
	if i < 0 || i >= len(xs) {
		return "none"
	}
	x := xs[i]
	x.Name += "?"
	return x.Name + xs[i].Name
}

func Pages(s source) (int, string) {
	p := s.Page()
	n := p.Next + len(p.Items)
	if len(p.Tags) > 1 {
		return n, p.Tags[1]
	}
	return n, ""
}

func KeepPage(s source) int {
	p := s.Page()
	p.Tags = append([]string{"a"}, p.Tags...)
	return len(p.Tags) + len(s.Page().Tags)
}

func Pointers(s source) int {
	n := 0
	for _, x := range s.Pointers() {
		if x != nil {
			n += x.N
		}
	}
	return n
}

func PointersUnchecked(s source) int {
	n := 0
	for _, x := range s.Pointers() {
		n += x.N
	}
	return n
}

func WritePointer(s source) int {
	xs := s.Pointers()
	if len(xs) == 0 || xs[0] == nil {
		return 0
	}
	xs[0].N++
	return xs[0].N + s.Pointers()[0].N
}

func Nested(s source) int {
	if s.Self() == nil {
		return -1
	}
	return s.Self().Count()
}

func NestedChecked(s source) int {
	t := s.Self()
	if t == nil {
		return -1
	}
	return t.Count() + len(t.Ints(1))
}

func Lookup(s source, name string) int {
	t, ok := s.Lookup(name)
	if !ok || t == nil {
		return 0
	}
	return first(t.More(), s.Count())
}

func first(xs []int, other int) int {
	if len(xs) == 0 {
		return other
	}
	return xs[0]
}

func Sources(s source) int {
	n := 0
	for i, t := range s.Sources() {
		if t != nil {
			n += (i + 1) * t.Count()
		}
	}
	return n
}

func SourcesUnchecked(s source) int {
	n := 0
	for _, t := range s.Sources() {
		n += t.Count()
	}
	return n
}

func Rows(s source) int {
	n := 0
	for _, row := range s.Rows() {
		n = n*2 + len(row)
		if len(row) > 0 {
			n += row[len(row)-1]
		}
	}
	return n
}

func WriteRow(s source) int {
	rows := s.Rows()
	if len(rows) == 0 || len(rows[0]) == 0 {
		return 0
	}
	rows[0][0] = 9
	return s.Rows()[0][0]
}

// The order of a read and a call that writes is open in Go.
type counter struct {
	N  int
	Xs []int
}

func (c *counter) load(s source) int { c.Xs = s.Ints(c.N); c.N++; return len(c.Xs) }

func Load(s source, x int) (int, int) {
	c := counter{N: x, Xs: []int{1, 2}}
	n := c.load(s)
	return n + c.N, sum(c.Xs)
}

func LoadTwice(s source) int {
	var c counter
	a, b := c.load(s), len(c.Xs)
	old := c.Xs
	c.load(s)
	return a*100 + b*10 + sum(old) + sum(c.Xs)
}

func KeepWrite(s source) int {
	c := counter{Xs: s.Ints(0)}
	if len(c.Xs) != 0 {
		c.Xs[0] = 7
	}
	return sum(s.More()) + sum(c.Xs)
}

type fixed int

func (f fixed) Count() int { return int(f) }

type counted interface{ Count() int }

func Mixed(s source, x int) int {
	n := 0
	for _, c := range []counted{fixed(x), s, fixed(2)} {
		n = n*3 + c.Count()
	}
	return n
}

func Two(a, b source) int { return a.Count() - len(b.Ints(0)) }

func Loop(s source, n int) int {
	total := 0
	for i := 0; i < n && i < 5; i++ {
		for _, x := range s.Ints(i) {
			if x == i {
				break
			}
			total += x
		}
	}
	return total
}

func Reverse(s source) []int {
	var out []int
	xs := s.Ints(0)
	for i := len(xs) - 1; i >= 0; i-- {
		out = append(out, xs[i])
	}
	return out
}

func Return(s source) []int { return s.Ints(0) }

func Swap(s source) (int, int) {
	xs, ys := s.Ints(0), s.More()
	xs, ys = ys, xs
	return len(xs), len(ys)
}

// Known is an interface that the code itself gives a value of a known type.
func Known(c counted, x int) int {
	n := 0
	for i, k := range []counted{fixed(x), c, nil, c} {
		if k != nil {
			n += k.Count() * (i + 1)
		}
	}
	return n
}

func KnownUnchecked(c counted, more bool) int {
	var k counted = fixed(4)
	if more {
		k = c
	}
	return k.Count()
}

type failed struct{ N int }

func (failed) Error() string { return "failed" }

func Errors(s source) int {
	names, err := s.Names()
	var f failed
	if errors.As(err, &f) {
		return f.N
	}
	if errors.Is(err, errGone) {
		return -1
	}
	if err != nil {
		return -2
	}
	return len(names)
}

var errGone = errors.New("gone")

type pointed struct{ N int }

func (p *pointed) Count() int { return p.N }

// Typed has an interface that is not nil and holds a nil pointer.
func Typed(c counted, which int) int {
	var k counted = (*pointed)(nil)
	switch which {
	case 0:
		k = c
	case 1:
		k = &pointed{which + 4}
	}
	if k == nil {
		return -1
	}
	return k.Count()
}

var errOdd = errors.New("odd")

// SkippedField looks into an error, so its model leaves out the lists in page.
func SkippedField(s source, text string) int {
	p := s.Page()
	_, err := strconv.Atoi(text)
	_ = errors.Is(err, errOdd)
	return p.Next
}
