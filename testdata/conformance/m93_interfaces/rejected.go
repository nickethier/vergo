package variants

import "fmt"

func Open(s Shape) int64     { return s.Area() }
func Equal(a, b any) bool    { return a == b }
func Stringer(v any) bool    { _, ok := v.(fmt.Stringer); return ok }
func Widen(b Body) any       { return b }
func Recursive(e Expr) int64 { return e.(Add).L.(Lit).N }

// Stale changes a struct after an interface may hold its address.
func Stale(n int64) int64 {
	x := Number{N: n}
	var b Body = &x
	if n > 100 {
		b = &Number{N: 1}
	}
	x.N++
	return b.(*Number).N
}

// StaleList changes a slice after an interface holds it.
func StaleList(n int32) int32 {
	xs := make([]int32, 1)
	var v any = xs
	xs[0] = n
	return v.([]int32)[0]
}

// StaleCall changes a struct after a function put its address in an interface.
func StaleCall(n int64) int64 {
	x := Number{N: n}
	b := wrap(&x)
	x.N++
	return b.(*Number).N
}

func wrap(x *Number) Body { return x }

// StaleMap changes a map after an interface holds it.
func StaleMap(n int) int {
	m := map[string]int{}
	var v any = m
	m["a"] = n
	return v.(map[string]int)["a"]
}

// StaleAppend overwrites an element of a slice that an interface holds.
func StaleAppend(xs []int32, n int32) int32 {
	var v any = xs
	_ = append(xs[:0], n)
	return v.([]int32)[0]
}

// Write changes a struct through an interface.
func Write(b Body) { b.(*Number).N = 1 }
