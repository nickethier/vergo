// Package scalar contains total functions for the proof performance experiments.
package scalar

func Add(x, y uint8) uint8 { return x + y }
func Max(x, y uint8) uint8 {
	if x < y {
		return y
	}
	return x
}
func Add64(x, y uint64) uint64 { return x + y }
func Flip(x bool) bool         { return !x }
