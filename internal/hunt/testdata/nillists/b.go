package nillists

import (
	"errors"
	"fmt"
	"slices"
	"sort"
	"strings"
)

type shelf struct {
	Name  string
	Items []int
	Next  *shelf
}

type rack struct {
	Top    box
	Shelf  *shelf
	Shelfs []box
}

var stock = []box{{Name: "a"}, {Name: "b", Items: []int{}}, {Name: "c", Items: []int{1, 2}}}

var none []int

var some = []int{1, 2}

var hollow = []int{}

func Stock(i int) (bool, int) {
	if i < 0 || i >= len(stock) {
		return false, -1
	}
	return stock[i].Items == nil, len(stock[i].Items)
}

func Globals(n int) (bool, bool, bool) { return none == nil, some == nil, hollow == nil }

func newShelf(name string, items []int) *shelf { return &shelf{Name: name, Items: items} }

func (s *shelf) bare() bool { return s == nil || s.Items == nil }

func Pointers(xs []int, n int) (bool, bool, bool) {
	s := newShelf("x", xs)
	t := &shelf{Next: s}
	if n > 2 {
		t.Items = []int{n}
	}
	return s.bare(), t.bare(), t.Next.bare()
}

func (s *shelf) fill(xs []int) {
	if len(xs) > 2 {
		s.Items = xs
		return
	}
	s.Items = s.Items[:0]
}

func Fill(a, b []int) (bool, bool, int) {
	s := newShelf("y", a)
	before := s.Items == nil
	s.fill(b)
	return before, s.Items == nil, len(s.Items)
}

func Copies(b box, n int) (bool, bool, bool) {
	c := b
	c.Items = nil
	d := b
	if n > 2 {
		d = c
	}
	return b.Items == nil, c.Items == nil, d.Items == nil
}

func Set(b box, n int) (bool, int) {
	if b.Items == nil {
		return true, 0
	}
	c := box{Items: append([]int{}, b.Items...)}
	if len(c.Items) > 0 {
		c.Items[0] = n
	}
	return c.Items == nil, len(c.Items)
}

func Boxes(bs []box, i int) (int, bool) {
	n := 0
	for j := range bs {
		if bs[j].Items == nil {
			n += j
		} else if len(bs[j].Items) == 0 {
			n += 100
		}
	}
	if i >= 0 && i < len(bs) {
		return n, bs[i].Items == nil
	}
	return n, false
}

func Append(bs []box, xs []int) (bool, int) {
	bs = append(bs, box{Items: xs}, box{})
	last := bs[len(bs)-2]
	return last.Items == nil, len(bs)
}

func parse(s string) ([]string, error) {
	if s == "" {
		return nil, nil
	}
	if s == "a" {
		return nil, errors.New("bad")
	}
	return strings.Split(s, ","), nil
}

func Parse(s string) (string, bool) {
	parts, err := parse(s)
	if err != nil {
		return err.Error(), parts == nil
	}
	if parts == nil {
		return "nothing", true
	}
	return fmt.Sprintf("%d", len(parts)), false
}

func Alternate(xs, ys []int, n int) (bool, bool) {
	a, b := xs, ys
	for i := 0; i < n && i < 5; i++ {
		a, b = b, a
	}
	return a == nil, b == nil
}

func Keep(xs []int) (bool, bool) {
	var last []int
	for i := range xs {
		if xs[i] > 1 {
			last = xs[i:]
		}
	}
	return last == nil, len(last) > 0
}

func KeepEmpty(xs []int) bool {
	var last []int
	for i := range xs {
		last = xs[i:i]
	}
	return last == nil
}

func Old(xs []int, n int) int {
	c := 0
	var prev []int
	for i := 0; i < 4; i++ {
		if prev == nil {
			c++
		}
		prev = nil
		if i == n {
			prev = xs
		}
	}
	return c
}

func Fixed(xs []int, n int) int {
	c := 0
	for i := range 3 {
		var part []int
		if i >= n {
			part = xs[:0]
		}
		if part == nil {
			c += i + 1
		}
	}
	return c
}

func Conditional(xs []int, n int) (bool, int) {
	out := xs
	if n > 0 {
		out = append(out, xs...)
	}
	if n > 1 {
		out = out[:0]
	}
	if n > 2 {
		out = append(out, n)
	}
	return out == nil, len(out)
}

func Sorted(xs []int) (bool, int) {
	ys := append([]int(nil), xs...)
	sort.Ints(ys)
	return ys == nil, len(ys)
}

func orDefault(xs, or []int) []int {
	if xs != nil {
		return xs
	}
	return or
}

func Defaults(xs, ys []int) []int { return orDefault(orDefault(xs, ys), []int{7}) }

func Deferred(xs []int) (out bool) {
	defer func() { out = !out }()
	return xs == nil
}

func Panics(xs []int) int {
	if xs == nil {
		panic("nil")
	}
	return xs[0]
}

func MapOf(m map[string][]int, k string) (bool, bool) {
	x, ok := m[k]
	return x == nil, ok
}

func MapSet(m map[string]int, n int) (bool, int) {
	if m == nil {
		m = map[string]int{}
	}
	return m == nil, len(m) + n
}

func merge(a, b map[string]int) map[string]int {
	if a == nil && b == nil {
		return nil
	}
	out := make(map[string]int, len(a)+len(b))
	for k, v := range a {
		out[k] = v
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

func Merge(a, b map[string]int) (bool, int) {
	out := merge(a, b)
	return out == nil, len(out)
}

func MapLoop(m map[string]int) (bool, int) {
	n := 0
	for _, v := range m {
		n += v & 7
	}
	return m == nil, n
}

type set map[int]bool

func (s set) has(k int) bool { return s != nil && s[k] }

func Set2(s set, k int) (bool, bool) { return s.has(k), set(nil).has(k) }

type pairs struct {
	Left, Right []string
}

func (p pairs) swap() pairs { return pairs{p.Right, p.Left} }

func Swap(p pairs) (bool, bool, pairs) {
	q := p.swap()
	return q.Left == nil, q.Right == nil, q
}

type holder[T any] struct{ xs []T }

func (h holder[T]) none() bool { return h.xs == nil }

func Holder(xs []int, s string) (bool, bool) {
	return holder[int]{xs}.none(), holder[string]{[]string{s}[:0]}.none()
}

func Array(n int) (bool, bool) {
	var a [4]int
	return a[:] == nil, a[:0] == nil
}

func Rack(r1 box, xs []int) (bool, bool, bool) {
	r := rack{Top: r1, Shelf: &shelf{Items: xs}, Shelfs: []box{{Items: xs}}}
	return r.Top.Items == nil, r.Shelf.Items == nil, r.Shelfs[0].Items == nil
}

func Walk(xs []int, f int) int {
	each := func(ys []int, g func([]int) int) int {
		if ys == nil {
			return -1
		}
		return g(ys)
	}
	return each(xs, func(zs []int) int {
		if zs == nil {
			return -2
		}
		return len(zs) + f
	})
}

type tin struct {
	Skip  func()
	Lid   string
	Items []int
}

type tray struct {
	Tin  tin
	Next *tin
}

type catalog interface {
	Tin(i int) tin
	Tins() []tin
	Tray() tray
}

func FromOutside(c catalog, i int) (bool, bool, int) {
	t := c.Tin(i)
	all := c.Tins()
	unset := 0
	for j := range all {
		if all[j].Items == nil {
			unset++
		}
	}
	return t.Items == nil, len(t.Items) == 0, unset
}

func NestedOutside(c catalog) (bool, bool, int) {
	t := c.Tray()
	return t.Tin.Items == nil, t.Next != nil && t.Next.Items == nil, len(t.Tin.Items)
}

func fillIn(buf []byte, c byte) int {
	for i := range buf {
		buf[i] = c
	}
	return len(buf)
}

// Filled asks after a helper has written to the list.
func Filled(n int, c byte) (bool, int, bool) {
	var none []byte
	some := make([]byte, max(0, min(n, 4)))
	k := fillIn(some, c) + fillIn(none, c)
	return some == nil, k, none == nil
}

type page struct {
	buf []byte
	at  int
}

func (p *page) put(c byte) {
	if p.buf == nil {
		p.buf = make([]byte, 4)
	}
	if p.at < len(p.buf) {
		p.buf[p.at] = c
		p.at++
	}
}

// LazyPage makes its buffer when it needs it.
func LazyPage(c byte, n int) (bool, bool, int, byte) {
	p := page{}
	before := p.buf == nil
	p.put(c)
	if n > 0 {
		p.put(c + 1)
	}
	return before, p.buf == nil, p.at, p.buf[1]
}

// Rest reads from the front of a list.
func Rest(xs []byte, n int) (bool, int) {
	if n < 0 || n > len(xs) {
		return xs == nil, -1
	}
	xs = xs[n:]
	return xs == nil, len(xs)
}

func filtered(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}

func Filtered(xs []int) (bool, int) {
	own := append([]int(nil), xs...)
	out := filtered(own)
	return out == nil, len(out)
}

// Behind gets a pointer.
func Behind(b *box, n int) (bool, bool, int) {
	if b == nil {
		return true, false, -1
	}
	if b.Items == nil {
		return false, true, len(b.Tags)
	}
	b.Items[0] = n
	return false, b.Items == nil, b.Items[0]
}

func grow(b *box, n int) {
	if b.Items == nil {
		b.Items = []int{}
	}
	if n > 0 {
		b.Items = append(b.Items, n)
	}
}

func Grow(b *box, n int) (bool, int) {
	if b == nil {
		return false, 0
	}
	grow(b, n)
	return b.Items == nil, len(b.Items)
}

// Dropped filters a list in place.
func Dropped(xs []int, n int) (bool, bool, int) {
	own := slices.Clone(xs)
	kept := own[:0]
	for _, x := range own {
		if x > n {
			kept = append(kept, x)
		}
	}
	return own == nil, kept == nil, len(kept)
}

func Groups(xs []int) (bool, bool) {
	groups := map[int][]int{}
	for _, x := range xs {
		groups[x&1] = append(groups[x&1], x)
	}
	return groups[0] == nil, groups == nil
}

type can struct {
	Lid   string
	Items []int
}

type press interface {
	Take(xs []int) int
	Pack(t can) error
	Fetch(at *can) bool
}

// Lent hands lists to code from outside and asks again.
func Lent(p press, xs []int) (bool, int, int) {
	own := append([]int(nil), xs...)
	n := p.Take(own)
	return own == nil, len(own), n
}

func LentField(p press, t can) (bool, string) {
	err := p.Pack(t)
	if err != nil {
		return t.Items == nil, err.Error()
	}
	return t.Items == nil, ""
}

func LentPointer(p press, xs []int) (bool, int) {
	t := can{Items: xs}
	p.Fetch(&t)
	return t.Items == nil, len(t.Items)
}
