package registries

import (
	"errors"
	"sync"
)

type chain struct {
	name string
	fs   []op
	n    int
}

func newChain(name string) *chain { return &chain{name: name} }

func (c *chain) use(f op) { c.fs = append(c.fs, f); c.n++ }
func (c *chain) useIf(yes bool, f op) {
	if !yes {
		return
	}
	c.fs = append(c.fs, f)
	c.n += 10
}
func (c *chain) run(x int) int {
	for _, f := range c.fs {
		x = f(x)
	}
	return x
}
func (c *chain) back(x int) int {
	for i := len(c.fs) - 1; i >= 0; i-- {
		x = c.fs[i](x) + i
	}
	return x
}
func (c chain) size() int       { return len(c.fs)*100 + c.n + len(c.name) }
func (c *chain) both(x int) int { return c.run(x)*3 + c.back(x) }
func (c *chain) next() int      { c.n++; return c.n }

func Chain(x int, a bool) int {
	c := newChain("ab")
	c.use(double)
	c.useIf(a, add(x))
	x = 3
	c.useIf(x > 2, add(1))
	return c.run(x)*7 + c.back(x) + c.size()
}
func ChainBranch(x int, a, b bool) int {
	var c chain
	if a {
		c.use(add(5))
		if b {
			c.use(double)
		}
	}
	c.name = "xyz"
	return c.both(x) + c.size()
}
func ChainNext(x int) int {
	c := &chain{n: x}
	a := c.next()
	b := c.next()
	if a+1 == b {
		c.use(add(a))
	}
	return c.run(b)*10 + c.n
}
func ChainOrder(x int) int {
	c := &chain{n: x}
	c.use(double)
	y := c.n + c.next()
	return y*10 + c.run(c.next())
}
func ChainLoop(xs []int) int {
	c := newChain("")
	c.use(double)
	sum := 0
	for _, x := range xs {
		c.n += x
		sum += c.run(x)
	}
	return sum*10 + c.n
}

var errTwice = errors.New("twice")

type registry struct {
	mu       sync.RWMutex
	handlers map[string]op
	fallback op
	calls    int
	names    []string
}

func newRegistry(fallback op) *registry {
	r := &registry{handlers: make(map[string]op)}
	r.fallback = fallback
	return r
}
func (r *registry) register(name string, f op) error {
	r.mu.Lock()
	defer r.mu.Unlock()
	if name == "" {
		return errKind
	}
	if _, ok := r.handlers[name]; ok {
		return errTwice
	}
	r.handlers[name] = f
	r.names = append(r.names, name)
	return nil
}
func (r *registry) handle(name string, x int) (int, bool) {
	r.mu.RLock()
	f, ok := r.handlers[name]
	r.mu.RUnlock()
	if !ok {
		if r.fallback == nil {
			return 0, false
		}
		return r.fallback(x), false
	}
	return f(x), true
}
func (r *registry) count(name string, x int) int {
	r.calls++
	f := r.handlers[name]
	if f == nil {
		return r.calls
	}
	return f(x) + r.calls
}

func Registry(a, b, name string, x int) (int, bool, bool, bool) {
	r := newRegistry(nil)
	first := r.register(a, double)
	second := r.register(b, add(x))
	n, ok := r.handle(name, x)
	return n*10 + len(r.names), ok, first == nil, second == errTwice
}
func RegistryFallback(a, name string, x int) int {
	r := newRegistry(add(-1))
	if err := r.register(a, double); err != nil {
		return len(r.names)
	}
	n, ok := r.handle(name, x)
	if ok {
		n = r.count(name, n)
	}
	return n*10 + r.count("zz", x)
}

type lazy struct{ m map[string]op }

func (l *lazy) set(k string, f op) {
	if l.m == nil {
		l.m = map[string]op{}
	}
	l.m[k] = f
}
func Lazy(k string, x int, c bool) int {
	var l lazy
	l.set("a", double)
	if c {
		l.set(k, add(1))
	}
	if f := l.m["a"]; f != nil {
		return f(x)
	}
	return 0
}
func LazyMaybe(k string, x int, c bool) int { // refused
	var l lazy
	if c {
		l.set(k, add(1))
	}
	if f := l.m["a"]; f != nil {
		return f(x)
	}
	return 0
}

// Refused: a second way to reach the struct, or a field that depends on a branch.
func fill(c *chain) { c.use(double) }
func ChainPassed(x int) int {
	c := newChain("")
	fill(c)
	return c.run(x)
}
func ChainCopied(x int) int {
	c := chain{}
	c.use(double)
	d := c
	d.use(add(1))
	c.use(add(2))
	return c.run(x)*100 + d.run(x)
}
func ChainKept(x int) int {
	c := newChain("")
	f := func() { c.use(double) }
	f()
	return c.run(x)
}
func Field(x int, a bool) int {
	r := newRegistry(double)
	if a {
		r.fallback = add(1)
	}
	n, _ := r.handle("a", x)
	return n
}
func ChainPart(x int) int {
	c := newChain("")
	c.use(double)
	p := &c.n
	*p = 9
	return c.run(x) + c.n
}
func ChainMethod(x int) int {
	c := newChain("")
	use := c.use
	use(double)
	return c.run(x) + c.n
}
