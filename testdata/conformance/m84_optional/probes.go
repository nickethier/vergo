package settings

import (
	"errors"
	"time"
)

// Settings leaves a field nil when the user did not set it.
type Settings struct {
	Retries *int64
	Name    *string
	Strict  *bool
	Wait    *time.Duration
	Limit   int64
}

// Level is a named number whose methods take a pointer.
type Level int64

func (l *Level) High() bool { return l != nil && *l > 5 }

// Of returns the address of its argument, and Zero one of a new number.
func Of(n int64) *int64 { return &n }

func Zero() *int64 { return new(int64) }

// Or reads an optional value of any type.
func Or[T any](p *T, other T) T {
	if p == nil {
		return other
	}
	return *p
}

// To works like Of for any type, and From gives zero for nil.
func To[T any](x T) *T { return &x }

func none[T any]() T {
	var zero T
	return zero
}

func From[T any](p *T) T {
	if p == nil {
		return none[T]()
	}
	return *p
}

func Copied(p *int64, s *string) Settings {
	return Settings{Retries: To(From(p)), Name: To(From(s))}
}

func (s *Settings) GetRetries() int64 {
	if s == nil {
		return 3
	}
	return Or(s.Retries, 3)
}

// Clamp keeps n between two optional bounds.
func Clamp(low, high *int64, n int64) int64 {
	if low != nil && n < *low {
		return *low
	}
	if high != nil && n > *high {
		return *high
	}
	return n
}

// Merge replaces what over sets.
func Merge(base, over Settings) Settings {
	if over.Retries != nil {
		base.Retries = over.Retries
	}
	if over.Name != nil {
		base.Name = over.Name
	}
	if over.Strict != nil {
		base.Strict = over.Strict
	}
	if over.Limit != 0 {
		base.Limit = over.Limit
	}
	return base
}

// Handler has a field without a model.
type Handler struct {
	N    int64
	call func()
}

// Handler belongs to a struct whose fields all have a model.
func (s Settings) Handler() *Handler {
	if s.Limit == 0 {
		return nil
	}
	return &Handler{N: s.Limit}
}

// Must panics if there is no number.
func Must(p *int64) int64 { return *p }

// Doubled returns nil for a negative number.
func Doubled(n int64) *int64 {
	if n < 0 {
		return nil
	}
	twice := n
	twice *= 2
	return &twice
}

func parse(n int64) (*int64, error) {
	if n < 0 {
		return nil, errors.New("negative")
	}
	return &n, nil
}

func Parsed(n int64) int64 {
	p, err := parse(n)
	if err != nil {
		return -1
	}
	return *p
}

// Sum adds the numbers that are there.
func Sum(ps []*int64) int64 {
	var sum int64
	for _, p := range ps {
		if p != nil {
			sum += *p
		}
	}
	return sum
}

// Repeated follows the pointer only if the loop runs.
func Repeated(p *int64, n int64) int64 {
	var sum int64
	for i := int64(0); i < n && i < 3; i++ {
		sum += *p
	}
	return sum
}

// LimitRef returns the address of a field.
func (s *Settings) LimitRef() *int64 { return &s.Limit }

func Limit(s *Settings) int64 { return *s.LimitRef() }

func Title(s Settings) string { return Or(s.Name, "untitled") }

func Delay(s Settings) time.Duration {
	if s.Wait != nil && *s.Wait > 0 {
		return *s.Wait
	}
	return time.Second
}

func Strict(s Settings) bool { return s.Strict != nil && *s.Strict }

func High(p *int64) bool { return (*Level)(p).High() }

// Filled puts new pointers into a struct.
func Filled(n int64, name string) Settings {
	strict := n > 0
	return Settings{Retries: &n, Name: &name, Strict: &strict}
}

func Default(p *int64) int64 {
	if p == nil {
		p = Of(8)
	}
	return *p
}

// The remaining functions stay outside the model.

var kept *int64

func keep(p *int64) *int64 { return p }

func Same(a, b *int64) bool     { return a == b }
func Set(p *int64, n int64)     { *p = n }
func Swap(a, b *int64)          { *a, *b = *b, *a }
func Save(p *int64)             { kept = p }
func Twice(p **int64) int64     { return **p }
func Row(p *[2]int64) int64     { return p[0] }
func Head(items []int64) *int64 { return &items[0] }
func Smallest(ps []*int64) int64 {
	var best *int64
	for _, p := range ps {
		if p != nil && (best == nil || *p < *best) {
			best = p
		}
	}
	return Or(best, 0)
}

// Stale changes a number after it kept the address.
func Stale(n int64) int64 {
	p := keep(&n)
	n++
	return *p
}

// StaleField changes a field after it kept the address.
func StaleField(s Settings) int64 {
	p := keep(&s.Limit)
	s.Limit++
	return *p
}
