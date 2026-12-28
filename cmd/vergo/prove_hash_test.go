package main

import "testing"

const hashSource = `package pay

import "math/bits"

func FNV(h uint64, b byte) uint64 { return (h ^ uint64(b)) * 0x100000001b3 }

func Boost(h, x uint64) uint64 { return h ^ (x + 0x9e3779b97f4a7c15 + h<<6 + h>>2) }

func Pair(a, b uint32) uint64 { return uint64(a)<<32 | uint64(b) }

func Finish(x uint64) uint64 {
	x ^= x >> 33
	x *= 0xff51afd7ed558ccd
	x ^= x >> 33
	return x
}

func Rotated(h, x uint64) uint64 { return bits.RotateLeft64(h, 5) ^ x }

type Point struct{ X, Y int32 }

func (p Point) Hash() uint64 { return Finish(uint64(uint32(p.X))<<32 | uint64(uint32(p.Y))) }

// Mix starts with a number of its own and mixes sums with shifts.
func Mix(n int32) int32 {
	k := uint32(n)
	k = (k ^ 61) ^ (k >> 16)
	k += k << 3
	k ^= k >> 4
	k += ^(k << 11)
	return int32(k)
}

func Even(h, x uint64) uint64 { return (h ^ x) * 2 }

func Halves(a, b uint64) uint64 { return a<<32 | b }
`

const hashTests = `package pay

func RuleByte(h uint64, a, b byte) bool     { return a == b || FNV(h, a) != FNV(h, b) }
func RuleState(g, h uint64, a byte) bool    { return g == h || FNV(g, a) != FNV(h, a) }
func RuleBoost(h, a, b uint64) bool         { return a == b || Boost(h, a) != Boost(h, b) }
func RulePair(a, b, c, d uint32) bool       { return a == c && b == d || Pair(a, b) != Pair(c, d) }
func RuleFinish(a, b uint64) bool           { return a == b || Finish(a) != Finish(b) }
func RuleRotated(g, h, x uint64) bool       { return g == h || Rotated(g, x) != Rotated(h, x) }
func RulePoint(p, q Point) bool             { return p == q || p.Hash() != q.Hash() }
func RuleMix(a, b int32) bool               { return (a == b) == (Mix(a) == Mix(b)) }
func RuleFalseBytes(g, h uint64, a, b byte) bool { return g == h && a == b || FNV(g, a) != FNV(h, b) }
func RuleFalseEven(g, h, x uint64) bool     { return g == h || Even(g, x) != Even(h, x) }
func RuleFalseHalves(a, b, c, d uint64) bool { return a == c && b == d || Halves(a, b) != Halves(c, d) }
`

func TestHashRules(t *testing.T) {
	proveRules(t, hashSource, hashTests, 11)
}
