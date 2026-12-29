// Package registries has functions that are kept in lists, maps, tables and
// structs, and changed on some paths.
package registries

type op func(int) int

func add(n int) op     { return func(x int) int { return x + n } }
func double(x int) int { return x * 2 }

func run(x int, fs []op) int {
	for _, f := range fs {
		x = f(x)
	}
	return x
}

// Fee applies the steps that the flags ask for, in the order of the appends.
// The second step reads the fee at the time of the append.
func Fee(x int, twice, extra bool) int {
	steps := []op{add(1)}
	if twice {
		steps = append(steps, double)
	}
	if extra {
		n := x
		steps = append(steps, add(n))
		x = 0
	}
	return run(x, steps)
}

// Shared shares a variable with a function that is in the list on some paths.
func Shared(n int, yes bool) int {
	seen := 0
	fs := []op{double}
	if yes {
		fs = append(fs, func(x int) int { seen += x; return x + 1 })
	}
	seen = 100
	n = run(n, fs)
	return n*1000 + seen + len(fs)
}

// Backward calls the last function first.
func Backward(x int, yes bool) int {
	fs := []op{add(3), double}
	if yes {
		fs = append(fs, add(-1))
	}
	for i := len(fs) - 1; i >= 0; i-- {
		x = fs[i](x)
	}
	return x
}

var units = map[string]op{
	"double": double,
	"next":   add(1),
	"none":   nil,
}

// Unit chooses a function by its name. The entry none has no function.
func Unit(name string, x int) int {
	f, ok := units[name]
	if !ok {
		return -1
	}
	if f == nil {
		return -2
	}
	return f(x)
}

// Missing panics for a name without a function.
func Missing(name string, x int) int { return units[name](x) }

type rule struct {
	name  string
	holds func(int) bool
	then  op
	last  bool
}

func above(n int) func(int) bool { return func(x int) bool { return x > n } }

var rules = []rule{
	{name: "large", holds: above(100), then: add(-10), last: true},
	{name: "even", holds: func(x int) bool { return x%2 == 0 }, then: double},
	{name: "small", holds: above(0), then: add(5)},
}

// Judge follows a table of rules until the last one that applies.
func Judge(x int) (int, string) {
	name := ""
	for _, r := range rules {
		if !r.holds(x) {
			continue
		}
		x, name = r.then(x), r.name
		if r.last {
			break
		}
	}
	return x, name
}

type chain struct {
	steps []func(op) op
	calls int
}

func (c *chain) use(step func(op) op) *chain { c.steps = append(c.steps, step); return c }

func (c *chain) wrap(f op) op {
	for i := len(c.steps) - 1; i >= 0; i-- {
		f = c.steps[i](f)
		c.calls++
	}
	return f
}

func atMost(n int) func(op) op {
	return func(next op) op { return func(x int) int { return min(next(x), n) } }
}

func after(n int) func(op) op {
	return func(next op) op { return func(x int) int { return next(x) + n } }
}

// Wrapped builds a chain of middleware. The first wrapper is on the outside.
func Wrapped(x, limit int, more bool) int {
	c := &chain{}
	c.use(atMost(limit)).use(after(1))
	if more {
		c.use(after(10))
	}
	f := c.wrap(double)
	return f(x)*10 + c.calls
}

type registry struct {
	by    map[string]op
	other op
}

func (r *registry) on(name string, f op) bool {
	if _, taken := r.by[name]; taken {
		return false
	}
	r.by[name] = f
	return true
}

func (r *registry) call(name string, x int) int {
	f, ok := r.by[name]
	if !ok {
		f = r.other
	}
	return f(x)
}

// Called looks a function up that methods added under a name.
func Called(name, own string, x int) int {
	r := registry{by: map[string]op{}, other: func(int) int { return 0 }}
	r.on("add", add(1))
	r.on(own, double)
	return r.call(name, x)
}

// Fallback replaces a function on one path, also when it is nil.
func Fallback(x int, own bool) int {
	var f op
	if own {
		f = add(x)
	}
	if f == nil {
		f = double
	}
	return f(x)
}
