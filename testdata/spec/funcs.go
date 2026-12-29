package spec

// func.call

func helper(a, b uint64) (uint64, uint64) { return b, a }
func DirectCall(a, b uint64) uint64 {
	x, y := helper(a, b)
	return x - y
}

// func.method

type Counter struct{ N uint64 }

func (c Counter) Value() uint64 { return c.N }
func (c *Counter) Add(d uint64) { c.N += d }

func (c *Counter) AddAll(n int) {
	for i := 0; i < n; i++ {
		c.Add(uint64(i))
	}
}
func (c *Counter) Shape(d uint64) (uint64, bool) { return c.N + d, c.N == 0 }
func (c *Counter) Same() *Counter                { return c }
func (c *Counter) Reset() *Counter               { c.N = 0; return c }

func (c *Counter) Inc() uint64 {
	c.N++
	return c.N
}

func LocalMethod(start uint64) uint64 {
	c := Counter{N: start}
	c.Add(2)
	return c.N
}

// LentStruct lets another function change its struct.
func LentStruct(start uint64) uint64 {
	c := Counter{N: start}
	double(&c)
	return c.N
}

func double(c *Counter) { c.N *= 2 }

// Tally holds a struct that its own methods change.
type Tally struct {
	Seen  Counter
	Calls uint64
}

func (t *Tally) Record(n uint64) {
	t.Calls++
	t.Seen.Add(n)
}

// ElementMethod changes a struct in a slice.
func ElementMethod(n uint64) uint64 {
	cs := make([]Counter, 2)
	cs[1].Add(n)
	return cs[1].N
}

// ArgumentElement changes a struct that belongs to its caller.
func ArgumentElement(cs []Counter) { cs[0].Add(1) }

// Go does not say whether c.N is read before or after the call.
func LocalUnordered(c Counter) uint64 { return c.N + c.Inc() }

type Session struct {
	Count uint64
	next  *Session
}

func (s *Session) Open() bool { return s.Count > 0 }
func (s *Session) Last() bool { return s.next == nil }

type Level uint8

func (l Level) High() bool { return l > 3 }
func (l *Level) Lower()    { *l-- }

type Grid [4]int

func (g *Grid) Clear() { *g = Grid{} }

// func.closure

func sortTwo(a, b uint64, less func(uint64, uint64) bool) (uint64, uint64) {
	if less(b, a) {
		return b, a
	}
	return a, b
}
func ClosureCapture(a, b uint64, desc bool) (uint64, uint64) {
	return sortTwo(a, b, func(x, y uint64) bool {
		if desc {
			return x > y
		}
		return x < y
	})
}

type settings struct{ limit int }

func withLimit(n int) func(*settings) { return func(s *settings) { s.limit = n } }
func newSettings(options ...func(*settings)) settings {
	s := settings{limit: 10}
	for _, option := range options {
		option(&s)
	}
	return s
}
func ClosureOptions(n int) int { return newSettings(withLimit(n)).limit }

func (s settings) over(n int) bool       { return n > s.limit }
func check(n int, f func(int) bool) bool { return f(n) }
func ClosureMethod(limit, n int) bool {
	s := settings{limit: limit}
	return check(n, s.over)
}
func ClosureUnknown(x uint64, f func(uint64) uint64) uint64 { return f(x) }
func ClosureMutable(x uint64) uint64 {
	f := func() uint64 { x++; return x }
	return f()
}
func ClosureBranch(limit, n int, more bool) bool {
	checks := []func(int) bool{settings{limit: limit}.over}
	if more {
		checks = append(checks, func(n int) bool { return n%2 == 0 })
	}
	for _, f := range checks {
		if !f(n) {
			return false
		}
	}
	return true
}

var table = map[string]func(int) int{"next": func(n int) int { return n + 1 }, "same": func(n int) int { return n }}

func ClosureTable(name string, n int) int { return table[name](n) }
func ClosureLoop(n int) int {
	var fs []func(int) int
	for i := range n {
		fs = append(fs, func(x int) int { return x + i })
	}
	for _, f := range fs {
		n = f(n)
	}
	return n
}
func ClosureResult(x uint64) (y uint64) {
	f := func() { y = x }
	f()
	return y
}

// func.recursion

func Even(n uint8) bool {
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}
func Odd(n uint8) bool {
	if n == 0 {
		return false
	}
	return Even(n - 1)
}
func Fib(n uint8) uint64 {
	if n < 2 {
		return uint64(n)
	}
	return Fib(n-1) + Fib(n-2)
}

// Splits calls itself in a loop.
func Splits(n uint8) uint64 {
	total := uint64(1)
	for i := range n {
		total += Splits(i)
	}
	return total
}

// func.variadic

func Variadic(xs ...uint64) int { return len(xs) }
func VariadicCall(x int) int    { return variadicFirst(x, 2) }
func VariadicAny(xs ...any) int { return len(xs) }

func VariadicFuncs(fs ...func()) int { return len(fs) }
func variadicFirst(xs ...int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

// func.generic

func Twin[T ~uint8 | ~uint16](x T) T { return x + x }

type Octet uint8

func GenericCall(x Octet) uint8 { return uint8(Twin(x)) }

type few[T comparable] []T

func (f few[T]) has(x T) bool { return len(f) > 0 && f[0] == x }

func GenericType(s string) bool { return few[string]{s}.has("a") }

func Described[T interface{ Size() int }](x T) int { return x.Size() }

// func.no_body

func compare(a, b string) int
func NoBody(a, b string) int { return compare(a, b) }
