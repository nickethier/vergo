// Package generics uses generic types and functions with ordinary type arguments.
package generics

import (
	"cmp"
	"slices"
)

// Set holds a set of values. Nothing here changes one.
type Set[T comparable] struct{ m map[T]struct{} }

func (s Set[T]) Has(v T) bool { _, ok := s.m[v]; return ok }

// Named reports whether both names are in the set.
func Named(s Set[string], a, b string) bool { return s.Has(a) && s.Has(b) }

// Stack is a stack of any values.
type Stack[T any] struct{ items []T }

func (s *Stack[T]) Push(x T) { s.items = append(s.items, x) }

// Pop reports false for an empty stack.
func (s *Stack[T]) Pop() (T, bool) {
	var zero T
	if len(s.items) == 0 {
		return zero, false
	}
	last := len(s.items) - 1
	x := s.items[last]
	s.items = s.items[:last]
	return x, true
}

func (s *Stack[T]) Len() int { return len(s.items) }

// Page has a stack in one of its fields.
type Page struct {
	Lines Stack[string]
	Edits int
}

func (p *Page) Write(s string) int {
	p.Lines.Push(s)
	p.Edits++
	return p.Lines.Len()
}

// Written changes the stack through the page and directly.
func Written(s string) (int, int, string) {
	var p Page
	p.Write("first")
	n := p.Write(s)
	x, _ := p.Lines.Pop()
	return n, p.Edits*10 + p.Lines.Len(), x
}

// Pair holds two values of different types.
type Pair[A, B any] struct {
	First  A
	Second B
}

func (p Pair[A, B]) Swap() Pair[B, A] { return Pair[B, A]{First: p.Second, Second: p.First} }

// Option is a value that may be missing.
type Option[T any] struct {
	value T
	ok    bool
}

func Some[T any](v T) Option[T] { return Option[T]{v, true} }
func None[T any]() Option[T]    { return Option[T]{} }

func (o Option[T]) OrElse(other T) T {
	if o.ok {
		return o.value
	}
	return other
}

// List has a method on a slice type.
type List[T any] []T

func (l List[T]) First() Option[T] {
	if len(l) == 0 {
		return None[T]()
	}
	return Some(l[0])
}

// Word is a named string.
type Word string

// Entry has a name and its length.
type Entry struct {
	Name string
	Size int
}

func words(s string) []string {
	var out []string
	for i := 0; i+1 < len(s); i++ {
		out = append(out, s[i:i+2])
	}
	return out
}

func entries(s string) []Entry {
	var out []Entry
	for i := range len(s) {
		out = append(out, Entry{Name: s[i : i+1], Size: i})
	}
	return out
}

// Found looks for a string in a list.
func Found(s string) bool { return slices.Contains(words(s), "ab") }

// Place looks for a struct in a list.
func Place(s string) int { return slices.Index(entries(s), Entry{"b", 1}) }

// Alike compares two lists of strings.
func Alike(s string) bool { return slices.Equal(words(s), words("abab")) }

// Highest is the last word in the order of strings.
func Highest(s string) string {
	w := words(s)
	if len(w) == 0 {
		return "none"
	}
	return slices.Max(w)
}

// Middle keeps a text between two others.
func Middle[T cmp.Ordered](low, x, high T) T { return max(low, min(x, high)) }

func Between(s string) string { return string(Middle(Word("ab"), Word(s), "b")) }

// Least uses min with three strings outside a generic function.
func Least(s string) string { return min("b", s, "ab") }

// Copied appends to a copy, which leaves the original alone.
func Copied(s string) (int, int) {
	w := words(s)
	c := append(slices.Clone(w), "x")
	return len(w), len(c)
}

// Popped uses a stack of strings and a stack of numbers.
func Popped(s string) (string, bool, int) {
	var texts Stack[string]
	numbers := &Stack[int]{}
	texts.Push("first")
	texts.Push(s)
	numbers.Push(len(s))
	x, ok := texts.Pop()
	if n, _ := numbers.Pop(); n > 2 {
		texts.Pop()
		_, ok = texts.Pop()
	}
	return x, ok, texts.Len() + numbers.Len()
}

// Swapped has two instances of one type, and one of them inside the other.
func Swapped(s string) (int, string) {
	p := Pair[string, int]{s, len(s)}
	q := Pair[Pair[string, int], bool]{p, true}
	r := q.Swap().Second.Swap()
	return r.First, r.Second
}

// Opened gets the first word of a list, if there is one.
func Opened(s string) string { return List[string](words(s)).First().OrElse("empty") }

// Keep returns the values that a test accepts.
func Keep[T any](xs []T, ok func(T) bool) []T {
	var out []T
	for _, x := range xs {
		if ok(x) {
			out = append(out, x)
		}
	}
	return out
}

// Kept passes a literal to a generic function.
func Kept(s string) int {
	n := len(s) / 2
	return len(Keep(entries(s), func(e Entry) bool { return e.Size >= n }))
}

// Total has a constraint with several types.
func Total[T ~int | ~uint8](xs []T) T {
	var sum T
	for _, x := range xs {
		sum += x
	}
	return sum
}

// Wrapped adds bytes, which wrap around at 256.
func Wrapped(s string) uint8 { return Total([]byte(s)) }

// Turned changes the elements of its own list of strings.
func Turned(xs []string) []string {
	c := slices.Clone(xs)
	slices.Reverse(c)
	return c
}
