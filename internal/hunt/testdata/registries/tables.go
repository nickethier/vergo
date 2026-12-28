package registries

import (
	"errors"
	"strings"
)

var steps = []func(string) string{strings.TrimSpace, func(s string) string { return s + "!" }, suffix("?")}

func suffix(t string) func(string) string { return func(s string) string { return s + t } }

func Steps(s string) string {
	for _, f := range steps {
		s = f(s)
	}
	return s
}
func StepsBack(s string) string {
	for i := len(steps) - 1; i >= 0; i-- {
		s = steps[i](s)
	}
	return s
}

var ops = map[string]op{"double": double, "inc": add(1), "neg": func(x int) int { return -x }, "nil": nil}

func Op(name string, x int) int {
	if f, ok := ops[name]; ok && f != nil {
		return f(x)
	}
	return 100
}
func OpDirect(name string, x int) int { return ops[name](x) } // It can panic.
func OpFound(name string) (bool, bool, int) {
	_, ok := ops[name]
	return ok, ops[name] == nil, len(ops)
}
func OpNil(name string, x int) int {
	f := ops[name]
	if f == nil {
		return -1
	}
	return f(f(x))
}
func OpFixed(x int) int { return ops["double"](x) + ops["inc"](x) }

var errKind = errors.New("kind")

type command struct {
	usage string
	args  int
	run   func(a, b int) (int, error)
	check func(int) bool
}

var commands = map[string]command{
	"add": {"add A B", 2, func(a, b int) (int, error) { return a + b, nil }, nil},
	"div": {usage: "div A B", args: 2, run: func(a, b int) (int, error) {
		if b == 0 {
			return 0, errKind
		}
		return a / b, nil
	}, check: func(a int) bool { return a > 0 }},
	"empty": {},
}

func Command(name string, a, b int) (int, bool) {
	c, ok := commands[name]
	if !ok {
		return -1, false
	}
	if c.run == nil {
		return c.args, true
	}
	if c.check != nil && !c.check(a) {
		return len(c.usage), false
	}
	n, err := c.run(a, b)
	return n, err == nil
}
func CommandUsage(name string) string { return commands[name].usage }
func CommandRun(name string, a, b int) int {
	n, _ := commands[name].run(a, b)
	return n
}

type kind int

const (
	kindA kind = iota + 1
	kindB
)

var handlers = map[kind]func(string, ...int) int{
	kindA: func(s string, xs ...int) int { return len(s) + len(xs) },
	kindB: func(s string, xs ...int) int {
		if len(xs) > 0 {
			return xs[0]
		}
		return -len(s)
	},
}

func Handle(k int, s string, x int) int {
	h, ok := handlers[kind(k)]
	if !ok {
		return 0
	}
	return h(s, x, k) + h(s)*2
}

var ruleTable = []rule{
	{"neg", 1, func(n int) bool { return n < 0 }, func(int) int { return 0 }},
	{"big", 2, func(n int) bool { return n > 9 }, add(-9)},
	{name: "none"},
}

func Rules(x int) (int, int) {
	cost := 0
	for i, r := range ruleTable {
		if r.when == nil {
			cost += i
			break
		}
		if r.when(x) {
			cost += r.cost
			x = r.then(x)
		}
	}
	return x, cost
}

var hook = double

func Hook(x int) int {
	if hook == nil {
		return 1
	}
	return hook(x)
}

var noHook func(int) int

func NoHook(x int) int {
	if noHook != nil {
		return noHook(x)
	}
	return x + 1
}

// Refused: something changes the variable.
var changed = []op{double}

func Changed(x int) int { return changed[0](x) }
func Change() bool      { changed[0] = add(1); return true }

var changedMap = map[string]op{"a": double}

func ChangedMap(x int) int { return changedMap["a"](x) }
func ChangeMap() bool      { m := changedMap; m["a"] = add(1); return true }

// Local maps.

func Local(name string, x int) int {
	n := 5
	m := map[string]op{"n": add(n), "x": func(y int) int { return x*10 + y }}
	n = 70
	if f, ok := m[name]; ok {
		return f(x) + n
	}
	return n
}
func LocalAdded(name, other string, x int) int {
	m := map[string]op{"a": double}
	m[other] = add(1)
	m["b"] = add(2)
	f, ok := m[name]
	if !ok {
		return x
	}
	m["a"] = add(1000)
	return f(x)*100 + m[name](x)
}
func LocalMaybe(name, other string, x int, c bool) int {
	m := make(map[string]op)
	if c {
		m[other] = add(x)
		x++
	}
	m["b"] = double
	if h := m[name]; h != nil {
		return h(x)
	}
	return -x
}
func LocalNil(name string) bool {
	m := map[string]op{"a": double}
	m["a"] = nil
	f, ok := m[name]
	return ok && f == nil
}
func LocalStructs(name string, x int) int {
	m := map[string]rule{"a": {name: "aa", cost: x, then: add(x)}, "": {then: double}}
	x *= 2
	r := m[strings.TrimSpace(name)]
	if r.then == nil {
		return -1
	}
	return r.then(x)*10 + r.cost + len(r.name)
}

// Refused: a second name for the map.
func Second(x int) int {
	m := map[string]op{"a": double}
	other := m
	other["a"] = add(1)
	return m["a"](x)
}
func write(m map[string]op) int { m["a"] = add(1); return 0 }
func SecondInside(x int) int {
	m := map[string]op{"a": double}
	write(m)
	return m["a"](x)
}
func SecondCaptured(x int) int {
	m := map[string]op{"a": double}
	f := func(y int) int { return m["a"](y) }
	m["a"] = add(1)
	return f(x)
}
func SecondLiteral(x int) int {
	m := map[string]op{"a": double}
	func() { m["a"] = add(1) }()
	return m["a"](x)
}
func NilMap(x int) int {
	var m map[string]op
	if x > 3 {
		m["a"] = double
	}
	return len(m)
}
func Deleted(x int, k string) int {
	m := map[string]op{"a": double}
	delete(m, k)
	if m["a"] == nil {
		return 0
	}
	return m["a"](x)
}
func Order(x int) int {
	n := 0
	for k := range ops {
		n = n*2 + len(k)
	}
	return n + x
}
