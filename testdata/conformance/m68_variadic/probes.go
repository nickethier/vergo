// Package variadic has functions with a ... parameter and calls to them.
package variadic

// Buffer takes an optional size.
func Buffer(name string, size ...int) (string, int) {
	if len(size) == 0 {
		return name, 16
	}
	return name, size[0]
}

func Sum(base int, xs ...int) int {
	for _, x := range xs {
		base += x
	}
	return base
}

// FirstSet returns the first name that is not empty.
func FirstSet(names ...string) string {
	for _, name := range names {
		if name != "" {
			return name
		}
	}
	return ""
}

type Limit struct {
	Min, Max int
	Strict   bool
}

func Allowed(x int, limits ...Limit) bool {
	for _, l := range limits {
		if x < l.Min || x > l.Max || l.Strict && x == l.Max {
			return false
		}
	}
	return true
}

func Rest(first uint8, rest ...uint8) []uint8 { return rest }

type Level int

func (l Level) In(levels ...Level) bool {
	for _, x := range levels {
		if x == l {
			return true
		}
	}
	return false
}

// A call can have no extra arguments, some of them, or a slice.

func Plain(name string) (string, int)            { return Buffer(name) }
func Sized(name string, n int) (string, int)     { return Buffer(name, n, 1) }
func Spread(name string, ns []int) (string, int) { return Buffer(name, ns...) }
func Total(a, b int) int                         { return Sum(a, b, -1, b) }
func Name(flag, env string) string               { return FirstSet(flag, env, "main") }
func Within(x, top int) bool                     { return Allowed(x, Limit{Max: 100}, Limit{0, top, true}) }
func Tail(a, b uint8) []uint8                    { return Rest(a, b, a+b) }
func High(l Level) bool                          { return l.In(3, 4) }

// Hottest takes floating-point numbers. A NaN never counts.
func Hottest(degrees ...float64) float64 {
	top := -273.15
	for _, d := range degrees {
		if d > top {
			top = d
		}
	}
	return top
}
