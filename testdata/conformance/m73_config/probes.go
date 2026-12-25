package config

import "errors"

// Limit and Config are read through pointers that may be nil.
type Limit struct {
	Max  int64
	Unit string
}

type Config struct {
	N      int64
	Limit  *Limit
	Spare  Limit
	Items  []int64
	labels map[string]string
	parent *Config
}

func (c *Config) GetN() int64 {
	if c != nil {
		return c.N
	}
	return 0
}

func (c *Config) GetLimit() *Limit {
	if c == nil {
		return nil
	}
	return c.Limit
}

func (l *Limit) GetMax() int64 {
	if l != nil {
		return l.Max
	}
	return 0
}

// Max reads a limit behind two pointers.
func Max(c *Config) int64 { return c.GetLimit().GetMax() }

// Clamp lowers n to the limit, if there is one.
func Clamp(c *Config, n int64) int64 {
	if max := c.GetLimit().GetMax(); max > 0 && n > max {
		return max
	}
	return n
}

func Within(c *Config, n int64) bool {
	return c != nil && c.Limit != nil && n <= c.Limit.Max
}

func ByValue(c Config, n int64) bool { return c.Limit != nil && n <= c.Limit.Max }

// Strict panics if either pointer is nil.
func Strict(c *Config) int64 { return c.Limit.Max }

// Late reads the limit before it looks at the pointer.
func Late(c *Config) int64 {
	n := c.N
	if c == nil {
		return -1
	}
	return n
}

func Unit(l *Limit) string {
	unset := l == nil
	if !unset {
		return l.Unit
	}
	return "none"
}

// Default returns a new limit for a missing one.
func Default(c *Config, n int64) *Limit {
	if l := c.GetLimit(); l != nil {
		return l
	}
	return &Limit{Max: n, Unit: "item"}
}

// Spare returns the address of a struct inside another.
func Spare(c *Config) *Limit { return &c.Spare }

// Either picks one of two pointers and reads it.
func Either(a, b *Limit) int64 {
	l := a
	if l == nil {
		l = b
	}
	return l.GetMax()
}

func Copy(l *Limit) Limit {
	if l == nil {
		return Limit{Max: 1}
	}
	return *l
}

// Total reads a slice behind a pointer in a loop.
func Total(c *Config) int64 {
	if c == nil {
		return 0
	}
	var sum int64
	for _, n := range c.Items {
		sum += min(n, c.Spare.Max)
	}
	return sum
}

// Unguarded finds a nil pointer only if the loop runs.
func Unguarded(c *Config, n int64) int64 {
	var sum int64
	for i := int64(0); i < n && i < 3; i++ {
		sum += c.N
	}
	return sum
}

// Built follows pointers to structs that it made.
func Built(n int64) int64 {
	c := &Config{N: n, Limit: &Limit{Max: n}, labels: map[string]string{}}
	return c.GetN() - Max(c)
}

// Updated changes a struct between two calls that keep no pointer to it.
func Updated(n int64) bool {
	var c Config
	unset := c.GetN()
	c.N = n
	return unset == 0 && c.GetN() == n
}

// Busy counts the pointers in a slice that are non-nil.
func Busy(limits []*Limit) int64 {
	var n int64
	for _, l := range limits {
		if l != nil && l.Max != 0 {
			n++
		}
	}
	return n
}

func FirstMax(limits []*Limit) int64 { return limits[0].Max }

func maybe(n int64) *Config {
	if n < 0 {
		return nil
	}
	return &Config{N: n}
}

func open(n int64) (*Config, error) {
	if n <= 0 {
		return nil, errors.New("no items")
	}
	return &Config{N: n}, nil
}

// Unchecked follows the pointer before it looks at the error.
func Unchecked(n int64) int64 {
	c, err := open(n)
	got := c.N
	if err != nil {
		return 0
	}
	return got
}

// Known calls a function with a loop over pointers, and Next one that handles a
// pointer that no value here has.
func Known(limits []*Limit) bool { return Busy(limits) >= 0 }
func Next(n int64) int64         { return Maybe(n) + 1 }

type Node struct {
	N    int64
	Kids []*Node
}

func Leaf(n *Node) bool { return n != nil && n.N > 0 }

// The remaining functions stay outside the model.

var kept *Config

// Reversed compares two pointers. The answer depends on their addresses.
func Reversed(a *Limit, c *Config) bool { return a == c.Limit }

func Save(c *Config)         { kept = c }
func Kept() int64            { return kept.GetN() }
func Labels(c *Config) int   { return len(c.labels) }
func Parent(c *Config) bool  { return c.parent != nil }
func First(c *Config)        { c.Items[0] = 1 }
func Whole(c *Config) Config { return *c }

// Stale has a pointer to a struct that changes afterwards.
func Stale(n int64) int64 {
	var l Limit
	c := Config{Limit: &l}
	l.Max = n
	return c.Limit.Max
}

// Depth walks a list.
func Depth(c *Config) (n int64) {
	for ; c != nil; c = c.parent {
		n++
	}
	return n
}

// Both writes to the limit that it reads through another pointer.
func Both(c *Config, l *Limit) int64 {
	l.Max = 5
	return c.Limit.Max
}

type Pair struct{ A, B *Limit }

// Equal compares structs, and so the pointers in them.
func Equal(a, b Pair) bool { return a == b }

func Boxed(l *Limit) any { return l }

func Looped(n int) int64 {
	var l Limit
	var last *Limit
	for i := 0; i < n; i++ {
		l.Max++
		last = &l
	}
	return last.GetMax()
}

func Numbers(p *Limit, xs []int64) int64 {
	xs[0] = 2
	return p.Max
}

// Counter has methods that check for nil and change it.
type Counter struct {
	n    int64
	open bool
}

func (c *Counter) Add(n int64) {
	if c == nil || n < 0 {
		return
	}
	c.n += n
}

func (c *Counter) Count() int64 {
	if c != nil {
		return c.n
	}
	return 0
}

// Counted calls methods that write and methods that test for nil.
func Counted(n int64) int64 {
	c := Counter{open: true}
	c.Add(n)
	c.Add(-1)
	return c.Count()
}

// Moved writes through one of two pointers, so its callee can get a nil.
func Moved(a, b *Counter) int64 {
	a.n = 1
	return b.Count()
}

// Relabeled sets a field without a model where the pointer can be nil.
func Relabeled(n int64) int64 {
	c := maybe(n)
	c.labels = nil
	return n
}

func Maybe(n int64) int64 { return maybe(n).GetN() }

func Kids(n *Node) int { return len(n.Kids) }

// Shown has a slice of pointers to a struct that changes afterwards.
func Shown(n int64) int64 {
	var l Limit
	all := []*Limit{&l}
	l.Max = n
	return FirstMax(all)
}

func pick(l *Limit) []*Limit { return []*Limit{l} }

func Picked(n int64) int64 {
	var l Limit
	all := pick(&l)
	l.Max = n
	return FirstMax(all)
}

// Present returns a new slice of the pointers that are not nil.
func Present(all []*Limit) []*Limit {
	var out []*Limit
	for _, l := range all {
		if l != nil {
			out = append(out, l)
		}
	}
	return out
}

// plans has limits, whose pointers have no model.
var plans = map[string]*Limit{"free": {Max: 10}, "pro": {Max: 100}}

func Planned(name string) int64 { return plans[name].GetMax() }

// Int and List share their names with types of Lean.
type Int struct {
	Low bool
	Abs int64
}

type List struct {
	Head  *Int
	Items []int64
	Exp   int64
}

func Listed(l *List, n int64) List {
	if l == nil || l.Head == nil {
		return List{Head: &Int{Low: n < 0, Abs: n}, Exp: n}
	}
	return List{Head: l.Head, Items: l.Items, Exp: l.Exp}
}
