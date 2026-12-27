package core_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Go does not order the read of an element, or of a variable through a pointer,
// against a call in the same statement. The native results show that gc reads the
// rejected ones after the call. The model would read them before it.
func TestElementOrder(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.org/order\n\ngo 1.26\n",
		"order.go": `package order

import "slices"

type P struct{ A, B int }

func (p *P) Inc() int { p.A++; return p.A }

type L struct {
	Xs, Ys []int
	Ps     []P
	Arr    [3]uint8
}

func (l *L) Set(x int) int  { l.Xs[0] = x; return x }
func (l *L) Trunc() int     { l.Xs = append(l.Xs[:0], 5); return 5 }
func (l *L) Push(x int) int { l.Xs = append(l.Xs, x); return 5 }
func (l *L) Sort() int      { slices.Sort(l.Xs); return 5 }
func (l *L) SetP() int      { l.Ps[0].A = 5; return 5 }
func (l *L) Mark() int      { l.Arr[1] = 5; return 5 }
func (l *L) Items() []int   { return l.Xs }
func fill(b []byte) int     { b[0] = 5; return 5 }
func first(xs []int) int    { return xs[0] }
func sum(xs []int) (n int) {
	ys := make([]int, len(xs))
	for i, x := range xs {
		ys[i] = x
		n += ys[i]
	}
	return n
}

func Alias(a int) (int, int)   { l := L{Xs: []int{a}}; xs := l.Xs; return xs[0], l.Set(5) }
func Copied(a int) (int, int)  { l := L{Xs: []int{a}}; m := l; return m.Xs[0], l.Set(5) }
func Result(a int) (int, int)  { l := L{Xs: []int{a}}; return l.Items()[0], l.Set(5) }
func Part(a int) (int, int)    { l := L{Xs: []int{a, 1}}; xs := l.Xs[:1]; return xs[0], l.Set(5) }
func Built(a int) (int, int)   { xs := []int{a}; l := L{Xs: xs}; return xs[0], l.Set(5) }
func Shorter(a int) (int, int) { l := L{Xs: []int{a}}; xs := l.Xs; return xs[0], l.Trunc() }
func Sorted(a int) (int, int)  { l := L{Xs: []int{a + 8, 5}}; xs := l.Xs; return xs[0], l.Sort() }
func Append(a int) (int, []int) { xs := []int{a}; return xs[0], append(xs[:0], 5) }
func Closure(a int) (int, int) {
	xs := []int{a}
	s := xs
	f := func() int { xs = append(xs[:0], 5); return 5 }
	return s[0], f()
}
func Method(a int) (int, int)  { xs := []P{{a, 1}}; s := xs; xs[0].A = 4; return s[0].A, xs[0].Inc() }
func Field(a int) (int, int)   { p := P{4, a}; q := &p.A; return *q, p.Inc() }
func Local(a int) (int, int)   { q := &a; f := func() int { a = 5; return 5 }; return *q, f() }
func Element(a int) (int, int) { l := L{Ps: []P{{a, 1}}}; q := &l.Ps[0].A; return *q, l.SetP() }
func Array(a int) (uint8, int) { l := L{Xs: []int{a}}; q := &l.Arr[1]; return *q, l.Mark() }
func Byte() (byte, int)        { var b [2]byte; return b[0], fill(b[:]) }
func Text() (string, int)      { var b [2]byte; return string(b[:1]), fill(b[:]) }
func Handed(a int) (int, int)  { l := L{Xs: []int{a}}; xs := same(l.Xs, a); return xs[0], l.Set(5) }
func same(xs []int, a int) []int {
	if a > 1 {
		return slices.Clone(xs)
	}
	return xs
}
func (l *L) Both() (int, int)  { xs := l.Xs; return xs[0], l.Set(5) }

func Before(a int) (int, int)  { l := L{Xs: []int{a}}; xs := l.Xs; x := xs[0]; return x, l.Set(5) }
func Longer(a int) (int, int)  { l := L{Xs: []int{a}}; xs := l.Xs; return xs[0], l.Push(5) }
func Other(a int) (int, int)   { l := L{Xs: []int{4}, Ys: []int{a}}; ys := l.Ys; return ys[0], l.Set(5) }
func Reader(a int) (int, int)  { xs := []int{a}; return xs[0], sum(xs) + 5 - a }
func Cloned(a int) (int, int)  { xs := []int{a}; return xs[0], sorted(xs)[0] + 5 - a }
func sorted(xs []int) []int    { out := slices.Clone(xs); slices.Sort(out); return out }
func Called(a int) (int, int)  { l := L{Xs: []int{a}}; xs := l.Xs; return first(xs), l.Set(5) }
func Operand(a int) (int, int) { l := L{Xs: []int{a}}; xs := l.Xs; return max(first([]int{xs[0]})), l.Set(5) }
func Loaded(a int) (int, int)  { p := P{a, 4}; q := &p.A; x := *q; return x, p.Inc() + 4 - a }
func Used() (byte, int)        { var b [2]byte; n := fill(b[:]); return b[1], n }
func Ranged(a int) (n int, m int) {
	l := L{Xs: []int{a}, Ys: []int{4}}
	for _, y := range l.Ys {
		n, m = y-4+a, l.Set(y+1)
	}
	return
}
`,
		"order_test.go": `package order

import "testing"

func TestOrder(t *testing.T) {
	for i, f := range []func(int) (int, int){Alias, Copied, Result, Part, Built, Shorter, Sorted, Closure, Method, Field, Local, Element, Handed} {
		if x, y := f(1); x != 5 || y != 5 {
			t.Errorf("%d: got %d %d", i, x, y)
		}
	}
	for i, f := range []func(int) (int, int){Before, Longer, Other, Reader, Cloned, Called, Operand, Loaded, Ranged} {
		if x, y := f(1); x != 1 || y != 5 {
			t.Errorf("%d: got %d %d", i, x, y)
		}
	}
	x, _ := Array(1)
	b, _ := Byte()
	s, _ := Text()
	c, _ := Used()
	n, _ := Append(1)
	l := L{Xs: []int{1}}
	m, _ := l.Both()
	if x != 5 || b != 5 || s != "\x05" || c != 0 || n != 5 || m != 5 {
		t.Error(x, b, s, c, n, m)
	}
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	runNativeFixture(t, dir, "TestOrder")
	const element, field = "Go does not order an element read", "Go does not order a field read"
	for name, want := range map[string]string{
		"Alias": element, "Copied": element, "Result": element, "Part": element, "Built": element, "Shorter": element,
		"Sorted": element, "Append": element, "Closure": element, "Method": element, "Field": field, "Local": field,
		"Element": element, "Handed": element, "Array": field, "Byte": element, "Text": element, "L.Both": element,
	} {
		if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	for _, name := range []string{"Before", "Longer", "Other", "Reader", "Cloned", "Called", "Operand", "Loaded", "Ranged"} {
		got, err := core.Execute(evalLoad(t, dir, ".", name), []core.Value{{Word: 1}})
		if err != nil || got.Status != core.Returned || got.Results[0].Word != 1 || got.Results[1].Word != 5 {
			t.Errorf("%s: got %+v %v", name, got, err)
		}
	}
	evalLoad(t, dir, ".", "Used")
}
