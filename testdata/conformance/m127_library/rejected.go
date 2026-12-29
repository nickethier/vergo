package library

import (
	"log/slog"
	"math/big"
	"slices"
)

// Alias reads a list after its elements moved.
func Alias(xs []int) int {
	ys := slices.Clone(xs)
	zs := ys
	slices.Reverse(ys)
	if len(zs) == 0 {
		return 0
	}
	return zs[0]
}

// Cleared reads the elements that Compact leaves behind.
func Cleared(xs []int) []int {
	ys := slices.Clone(xs)
	zs := slices.Compact(ys)
	return ys[len(zs):]
}

// Turn changes the list of its caller and nothing says so.
func Turn(xs []string) { slices.Reverse(xs) }

// Closest repeats points, whose equality the model of Compact does not have.
func Closest(xs []float64) []float64 { return slices.Compact(slices.Clone(xs)) }

// Pay puts an element without a model into a map.
func Pay(f Fees, x *big.Int) int {
	f.By["me"] = x
	return len(f.By)
}

// Publish calls an element of a map.
func (b *Bus) Publish(topic string) error {
	if f, ok := b.handlers[topic]; ok {
		return f("")
	}
	return nil
}

// Shared returns a map whose elements the model does not have.
func Shared(m map[string]func()) map[string]func() { return m }

func Drop(m map[string]func(), k string) int {
	delete(m, k)
	return len(m)
}

// Text needs a string behind an unsafe pointer.
func Text(v slog.Value) string { return v.String() }

func Label(s string) string { return slog.StringValue(s).String() }
