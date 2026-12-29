// Package search verifies three predicate forms against the Go standard library.
package search

import "slices"

func nonzero(x byte) bool { return x != 0 }

func Named(xs []byte) int { return slices.IndexFunc(xs, nonzero) }

type Threshold byte

func (t Threshold) Below(x byte) bool { return Threshold(x) < t }

func Method(xs []byte, t Threshold) int { return slices.IndexFunc(xs, t.Below) }

func Capture(xs []byte, target byte) int {
	return slices.IndexFunc(xs, func(x byte) bool { return x == target })
}

func Partial(xs []byte, n byte) int {
	return slicesIndex(xs, func(x byte) bool { return n/x == 0 })
}

func Twice(xs []byte) int { return slicesIndex(xs, nonzero) + slicesIndex(xs, nonzero) }

// Nil calls a nil function, which panics.
func Nil(xs []byte) int { return slicesIndex(xs, nil) }
