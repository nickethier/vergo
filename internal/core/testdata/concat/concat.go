package concat

import (
	"errors"
	"strconv"
)

func Pair(a, b string) string        { return a + b }
func Tri(a, b, c string) string      { return a + b + c }
func Chain(a, b string) string       { return a + b + "!" }
func Group(a, b, c, d string) string { return (a + b) + (c + d) }
func Size(a, b string) int           { return len(a + b + "!") }

func Shared(a, b string) string {
	s := a + b + "!"
	_ = errors.New(s)
	return s
}

func Fault(n int) bool {
	_ = errors.New("index "+strconv.Itoa(1/n))
	return true
}

func Escape(n int) string {
	s := strconv.Itoa(n)
	_ = errors.New(s)
	return s
}
