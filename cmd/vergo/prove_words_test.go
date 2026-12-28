package main

import (
	"os"
	"strings"
	"testing"
)

// Rules about code that works with whole words of bits: bit sets, fields of a
// variable width, alignment and the functions of math/bits. Each false rule is a
// true one with the code or the claim slightly wrong.
const wordsSource = `package words

import (
	"errors"
	"math/bits"
)

type Set struct{ words []uint64 }

var ErrRange = errors.New("range")

// Read returns the width bits at pos, which can be in two words.
func (s *Set) Read(pos uint64, width int) (uint64, error) {
	if width < 0 || width > 64 {
		return 0, ErrRange
	}
	size := uint64(len(s.words)) * 64
	if pos > size || uint64(width) > size-pos {
		return 0, ErrRange
	}
	if width == 0 {
		return 0, nil
	}
	off := pos & 63
	v := s.words[pos>>6] >> off
	if off+uint64(width) > 64 {
		v |= s.words[pos>>6+1] << (64 - off)
	}
	if width < 64 {
		v &= 1<<width - 1
	}
	return v, nil
}

// Write needs a field that is in one word.
func (s *Set) Write(pos uint64, width uint8, v uint64) {
	m := uint64(1)<<width - 1
	s.words[pos>>6] = s.words[pos>>6]&^(m<<(pos&63)) | (v&m)<<(pos&63)
}

func (s *Set) Has(i uint) bool { return i/64 < uint(len(s.words)) && s.words[i/64]>>(i%64)&1 == 1 }

func Field(x uint64, off, width uint) uint64 { return x >> off & (1<<width - 1) }

func WithField(x uint64, off, width uint, v uint64) uint64 {
	m := uint64(1)<<width - 1
	return x&^(m<<off) | v&m<<off
}

// WithFieldLoose forgets to cut v off.
func WithFieldLoose(x uint64, off, width uint, v uint64) uint64 {
	m := uint64(1)<<width - 1
	return x&^(m<<off) | v<<off
}

func AlignDown(x uint64, log uint) uint64 { return x &^ (1<<log - 1) }
func AlignUp(x uint64, log uint) uint64   { return (x + 1<<log - 1) &^ (1<<log - 1) }

// CeilPow2 returns the smallest power of two that is not below n.
func CeilPow2(n uint64) uint64 {
	if n <= 1 {
		return 1
	}
	return 1 << bits.Len64(n-1)
}

func Log2(x uint64) int { return bits.Len64(x) - 1 }

func Lowest(x uint64) uint64 { return 1 << bits.TrailingZeros64(x) }

// First returns the lowest bit that is set in a list of words, or -1.
func First(words []uint64) int {
	for w, x := range words {
		if x != 0 {
			return w<<6 + bits.TrailingZeros64(x)
		}
	}
	return -1
}

func Has(words []uint64, i int) bool {
	return i >= 0 && i>>6 < len(words) && words[i>>6]&(1<<(i&63)) != 0
}

func Any(words []uint64) bool {
	for _, x := range words {
		if bits.OnesCount64(x) > 0 {
			return true
		}
	}
	return false
}

func Widest(words []uint64) int {
	n := 0
	for _, x := range words {
		n = max(n, bits.Len64(x))
	}
	return n
}
`

const wordsTests = `package words

import "math/bits"

func RuleReadFits(s Set, pos uint64, width int) bool {
	v, err := s.Read(pos, width)
	return err != nil || width == 64 || v < 1<<width
}
func RuleWriteRead(n uint16, pos uint64, w uint8, v uint64) bool {
	if w > 64 || pos&63+uint64(w) > 64 || pos >= uint64(n) {
		return true
	}
	s := &Set{make([]uint64, (uint64(n)+63)/64)}
	s.Write(pos, w, v)
	return w == 64 || s.words[pos>>6]>>(pos&63)&(1<<w-1) == v&(1<<w-1)
}
func RuleField(x uint64, off, width uint, v uint64) bool {
	return width > 64 || off > 64-width || Field(WithField(x, off, width, v), off, width) == v&(1<<width-1)
}
func RuleOtherField(x uint64, off, width uint, v uint64, i uint) bool {
	return i >= off && i-off < width || WithField(x, off, width, v)>>i&1 == x>>i&1
}
func RuleAlignDown(x uint64, log uint) bool {
	d := AlignDown(x, log)
	return log >= 64 || d <= x && x-d < 1<<log && d&(1<<log-1) == 0
}
func RuleAlignUp(x uint64, log uint) bool {
	u := AlignUp(x, log)
	return log >= 64 || x > 1<<63 || u >= x && u-x < 1<<log
}
func RuleCeilPow2(n uint64) bool {
	c := CeilPow2(n)
	return n > 1<<63 || c >= n && c&(c-1) == 0 && (n <= 1 || c/2 < n)
}
func RuleLog2(x uint64) bool   { return x == 0 || x>>Log2(x) == 1 }
func RuleLowest(x uint64) bool { return x == 0 || x&Lowest(x) != 0 && x&(Lowest(x)-1) == 0 }
func RuleOnes(x uint64) bool {
	return bits.OnesCount64(x) <= 64 && (bits.OnesCount64(x) == 0) == (x == 0)
}
func RuleFirst(words []uint64) bool {
	n := First(words)
	return len(words) > 1<<20 || n == -1 || Has(words, n)
}
func RuleAny(words []uint64, i int) bool {
	return i < 0 || i >= len(words) || words[i] == 0 || Any(words)
}
func RuleWidest(words []uint64) bool { return Widest(words) >= 0 && Widest(words) <= 64 }

// The rules below are false.
func RuleFalseField(x uint64, off, width uint, v uint64) bool {
	return off > 63 || Field(WithField(x, off, width, v), off, width) == v&(1<<width-1)
}
func RuleFalseLoose(x uint64, off, width uint, v uint64, i uint) bool {
	return i >= off && i-off < width || WithFieldLoose(x, off, width, v)>>i&1 == x>>i&1
}
func RuleFalseAlignUp(x uint64, log uint) bool { return log >= 64 || AlignUp(x, log) >= x }
func RuleFalseCeilPow2(n uint64) bool          { return CeilPow2(n) >= n }
func RuleFalseWidest(words []uint64) bool      { return Widest(words) < 64 }
`

// Vergo proves once what the functions of math/bits return, and reads masks and
// shifts of any width bit by bit.
func TestWordRules(t *testing.T) {
	proveRules(t, wordsSource, wordsTests, 18)
}

// These rules need no library about words. Vergo has to try the code of
// math/bits itself, and not spend its time on the shifts in the definitions that
// every model with integers has.
func TestRulesBesideWords(t *testing.T) {
	data, err := os.ReadFile("../../testdata/rules/shop/examples/paging/paging_test.go")
	if err != nil {
		t.Fatal(err)
	}
	proveRules(t, "package pay\n", strings.Replace(string(data), "package paging", "package pay", 1), 2)
}
