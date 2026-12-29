package registries

// Keys that repeat, and stores under a branch.
func Replace(a, b, k string, x int, c bool) int {
	m := map[string]op{}
	m[a] = double
	if c {
		m[b] = add(x)
		m[a] = add(3)
	}
	m[b+"x"] = nil
	f, ok := m[k]
	if ok && f == nil {
		return -5
	}
	if !ok {
		return len(k)
	}
	return f(x)
}
func NumberKeys(a uint8, k uint8, x int) int {
	m := map[uint8]op{1: double, 255: add(9)}
	m[a] = add(1)
	m[a+1] = add(2)
	if f := m[k]; f != nil {
		return f(x)
	}
	return 0
}
func BoolKeys(k bool, x int) int {
	m := map[bool]op{true: double}
	if _, ok := m[k]; !ok {
		m[false] = add(4)
	}
	return m[k](x)
}

// The store evaluates its value and key before the next statement.
func StoreOrder(x int) int {
	m := map[int]op{}
	n := x
	m[n] = add(n)
	n++
	m[n] = add(n * 10)
	n = 0
	return m[x](1)*1000 + m[x+1](2) + n
}
func StoreInLoop(xs []int, x int) int {
	m := map[int]op{0: double}
	for _, y := range xs {
		m[y] = add(y)
	}
	if f := m[x]; f != nil {
		return f(x)
	}
	return -1
}
func MapLen(a, b string) int {
	m := map[string]op{"a": double}
	m[a] = double
	m[b] = double
	return len(m)
}
func Nested(k string, x int) int {
	m := map[string]op{"a": double, "b": add(x)}
	outer := map[string]op{"c": m[k], "d": func(y int) int { return m["b"](y) * 2 }}
	if f := outer[k+""]; f != nil {
		return f(x)
	}
	if f := outer["c"]; f != nil {
		return f(x) + 1
	}
	return 0
}
func ReadInLoop(ks []string, x int) int {
	for i, k := range ks {
		f, ok := ops[k]
		if !ok {
			continue
		}
		if f == nil {
			return -i
		}
		x = f(x)
	}
	return x
}
func Sum(ks []string, x int) (total int) {
	for _, k := range ks {
		if c, ok := commands[k]; ok && c.run != nil {
			n, err := c.run(x, total)
			if err != nil {
				return -1
			}
			total += n
		}
	}
	return total
}
func Mutates(x int) int {
	n := 1
	m := map[string]func(){"inc": func() { n += x }, "reset": func() { n = 0 }}
	m["inc"]()
	m["inc"]()
	if x > 5 {
		m["reset"]()
	}
	return n
}
func MutatesBy(k string, x int) int {
	n := 1
	m := map[string]func(int){"inc": func(y int) { n += y }, "set": func(y int) { n = y }}
	if f, ok := m[k]; ok {
		f(x)
		f(x)
	}
	return n
}

type shape struct{ w, h int }

func (s shape) area() int       { return s.w * s.h }
func (s *shape) grow(n int)     { s.w += n }
func (s shape) scale(n int) int { return s.area() * n }

var measures = map[string]func(shape) int{"area": shape.area, "width": func(s shape) int { return s.w }}

func Measure(k string, w, h int) int {
	f := measures[k]
	if f == nil {
		return -1
	}
	return f(shape{w, h})
}
func Grow(k string, w int) int {
	s := &shape{w, 2}
	m := map[string]func(*shape, int){"grow": (*shape).grow, "flat": func(s *shape, n int) { s.h = n }}
	if f, ok := m[k]; ok {
		f(s, 3)
	}
	return s.area()
}
func Bound(k string, w int) int {
	s := shape{w, 2}
	m := map[string]op{"scale": s.scale}
	s.w = 100
	if f := m[k]; f != nil {
		return f(2) + s.w
	}
	return s.area()
}

type event struct {
	kind string
	n    int
}
type bus struct {
	on    map[string][]func(event) int
	first func(event) int
	log   []string
}

func (b *bus) emit(e event) int {
	b.log = append(b.log, e.kind)
	if b.first == nil {
		return -1
	}
	return b.first(e)
}
func Bus(kind string, n int, listen bool) int {
	b := &bus{}
	if listen {
		b.first = func(e event) int { return e.n + len(e.kind) }
	}
	a := b.emit(event{kind, n})
	b.first = nil
	c := b.emit(event{kind: "x"})
	return a*10 + c + len(b.log)
}

type limits struct {
	low, high int
	ok        func(int) bool
	next      *limits
}

func Defaults(x int, custom bool) bool {
	l := limits{low: 1, high: 10}
	if l.ok == nil {
		l.ok = func(n int) bool { return n >= l.low }
	}
	if custom {
		l.high = 5
	}
	return l.ok(x) && x <= l.high
}

var chainTable = [...]op{double, add(1)}

func Array(x int) int {
	for _, f := range chainTable {
		x = f(x)
	}
	return x
}

var (
	pairA, pairB = double, add(2)
	tables       = map[string][]op{"a": {double}}
	usesTable    = []op{func(x int) int { return ops["inc"](x) }, pairB}
)

func Pairs(x int) int { return pairA(x) + pairB(x) }
func Tables(k string, x int) int {
	for _, f := range tables[k] {
		x = f(x)
	}
	return x
}
func Uses(x int) int {
	for _, f := range usesTable {
		x = f(x)
	}
	return x
}

var hits int
var counting = []func(){func() { hits++ }}

func Counts() int {
	for _, f := range counting {
		f()
	}
	return hits
}

var fromVar = 4
var keepsVar = []op{add(fromVar)}

func KeepsVar(x int) int { return keepsVar[0](x) }
func SetVar(x int) int   { fromVar = x; return x }

func lookup(m map[string]op, k string, x int) int {
	f, ok := m[k]
	if !ok {
		return -1
	}
	return f(x)
}
func Passed(k string, x int) int {
	m := map[string]op{"a": double}
	m["b"] = add(x)
	return lookup(m, k, x)*10 + lookup(ops, k, x) + lookup(nil, k, x)
}
func PassedLater(k string, x int) int {
	m := map[string]op{"a": double}
	n := lookup(m, k, x)
	m["b"] = add(x)
	return lookup(m, k, x) + n
}
