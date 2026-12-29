// Package random asks math/rand and math/rand/v2 for numbers.
package random

import (
	old "math/rand"
	"math/rand/v2"
	"time"
)

type Level int8

func Int() int                                { return rand.Int() }
func IntN(n int) int                          { return rand.IntN(n) }
func Int32N(n int32) int32                    { return rand.Int32N(n) }
func Int64N(n int64) int64                    { return rand.Int64N(n) }
func UintN(n uint) uint                       { return rand.UintN(n) }
func Uint32N(n uint32) uint32                 { return rand.Uint32N(n) }
func Uint64N(n uint64) uint64                 { return rand.Uint64N(n) }
func NLevel(n Level) Level                    { return rand.N(n) }
func NDuration(n time.Duration) time.Duration { return rand.N(n) }
func NByte(n uint8) uint8                     { return rand.N(n) }
func Float64() float64                        { return rand.Float64() }
func Float32() float32                        { return rand.Float32() }
func OldInt() int                             { return old.Int() }
func OldIntn(n int) int                       { return old.Intn(n) }
func OldInt31n(n int32) int32                 { return old.Int31n(n) }
func OldInt63n(n int64) int64                 { return old.Int63n(n) }
func OldFloat64() float64                     { return old.Float64() }
func OldFloat32() float32                     { return old.Float32() }

// Dice throws a few dice, each of which can show another number.
func Dice(n int) int {
	sum := 0
	for range n & 3 {
		sum = sum*10 + rand.IntN(6) + 1
	}
	return sum
}

// Pair calls one function twice in a statement.
func Pair(n int) int { return throw(n)*100 + throw(n) }

func throw(n int) int { return rand.IntN(n) }

// Jitter waits between half of d and d.
func Jitter(d time.Duration) time.Duration {
	if d < 2 {
		return d
	}
	return d/2 + rand.N(d/2)
}

// The model has none of these.

func Generator(r *rand.Rand, n int) int { return r.IntN(n) }
func Seeded(n int) int                  { return rand.New(rand.NewPCG(1, 2)).IntN(n) }
func OldSeeded(n int) int               { return old.New(old.NewSource(1)).Intn(n) }
func Seed(n int) int                    { old.Seed(4); return old.Intn(n) }
func Perm(n int) int                    { return len(rand.Perm(n)) }
func Shuffle(xs []int) []int {
	rand.Shuffle(len(xs), func(i, j int) { xs[i], xs[j] = xs[j], xs[i] })
	return xs
}
func Value(n int) int { f := rand.IntN; return f(n) }
