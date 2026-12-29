// Package private has code that the hunt calls only with -all.
package private

import (
	"context"
	"errors"
	"time"
)

type name string

func (n name) short() bool { return len(n) < 3 }

type gauge struct {
	Low, High int
	label     name
}

func (g *gauge) add(x int) (int, error) {
	if x < 0 {
		return 0, errors.New("negative")
	}
	g.High += x
	return g.High - g.Low, nil
}

func (g *gauge) reset() { g.High = g.Low }

func widest(gs ...gauge) (w int) {
	for _, g := range gs {
		w = max(w, g.High-g.Low)
	}
	return w
}

func raise(a *int, by int) { *a += by }

func next(_ context.Context, x int) int { return x + 1 }

// The hunt cannot write down these.
func later(t time.Time) time.Time { return t.Add(1) }
func apply(f func() int) int      { return f() }
func first[T any](xs []T) T       { return xs[0] }
