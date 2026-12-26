package shop

import "slices"

// Set is a set of values that is only read here.
type Set[T comparable] struct{ members map[T]struct{} }

func (s Set[T]) Has(v T) bool { _, ok := s.members[v]; return ok }

// Badge opens doors for a visitor.
type Badge struct {
	Owner string
	Roles []string
}

func (b Badge) HasRole(role string) bool { return slices.Contains(b.Roles, role) }

// CanOpen reports whether b opens a door. The blocked list wins over any role.
func CanOpen(b Badge, role string, blocked Set[string]) bool {
	return !blocked.Has(b.Owner) && (b.HasRole(role) || b.HasRole("admin"))
}

// Maybe is a setting that a customer may have left out.
type Maybe[T any] struct {
	value T
	set   bool
}

func Given[T any](v T) Maybe[T] { return Maybe[T]{v, true} }

func (m Maybe[T]) Or(other T) T {
	if m.set {
		return m.value
	}
	return other
}

// Greeting is the text on the badge printer.
func Greeting(name Maybe[string]) string { return "Hello " + name.Or("guest") }

// History keeps the latest values, the newest last.
type History[T any] struct{ items []T }

func (h *History[T]) Add(v T) { h.items = append(h.items, v) }

func (h *History[T]) Undo() (T, bool) {
	var none T
	if len(h.items) == 0 {
		return none, false
	}
	v := h.items[len(h.items)-1]
	h.items = h.items[:len(h.items)-1]
	return v, true
}

func (h *History[T]) Len() int { return len(h.items) }

// Convert applies f to every value.
func Convert[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, 0, len(xs))
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

// Owners lists the owners of some badges.
func Owners(bs []Badge) []string { return Convert(bs, func(b Badge) string { return b.Owner }) }

// Limited keeps v between low and high.
func Limited[T int | string](low, v, high T) T { return max(low, min(v, high)) }
