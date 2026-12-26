package tally

import (
	"bytes"
	"errors"
)

// Tally counts what a loop sees. Loops here call its methods.
type Tally struct {
	Good, Bad int64
	Open      bool
	notes     map[string]int
}

func (t *Tally) Mark(c byte) {
	if c == '!' {
		t.Bad++
	} else {
		t.Good++
	}
}

func (t *Tally) Failed() bool { return t.Bad > 0 }

// Next changes the tally and returns two results.
func (t *Tally) Next() (int64, bool) {
	t.Good++
	return t.Good, t.Good > 3
}

func New() *Tally { return &Tally{Open: true, notes: map[string]int{}} }

func Open(n int64) (*Tally, error) {
	if n < 0 {
		return nil, errors.New("negative")
	}
	return &Tally{Good: n}, nil
}

func Scan(s string) bool {
	var t Tally
	for i := 0; i < len(s); i++ {
		t.Mark(s[i])
	}
	return t.Failed()
}

type level struct{ depth int64 }

func (l *level) up()        { l.depth++ }
func (l *level) down() bool { l.depth--; return l.depth >= 0 }

// Balanced reports whether each ) has a ( before it.
func Balanced(s string) bool {
	var l level
	for i := 0; i < len(s); i++ {
		if s[i] == '(' {
			l.up()
		} else if s[i] == ')' && !l.down() {
			return false
		}
	}
	return l.depth == 0
}

// Built keeps a struct from a constructor.
func Built(n int64) int64 {
	t := New()
	for i := int64(0); i < n && t.Open; i++ {
		t.Mark('a')
		t.Open = i < 2
	}
	return t.Good
}

// Opened keeps a struct after it has checked the error.
func Opened(n int64) (int64, error) {
	t, err := Open(n)
	if err != nil {
		return 0, err
	}
	for range 3 {
		if got, ok := t.Next(); ok {
			return got, nil
		}
	}
	return -t.Good, nil
}

// Sum uses the fields without a method.
func Sum(xs []int64) int64 {
	var t Tally
	for _, x := range xs {
		t.Good += x
		t.Open = !t.Open
	}
	if t.Open {
		return -t.Good
	}
	return t.Good
}

// Countdown has no other variable in its loop.
func Countdown(n int64) int64 {
	t := Tally{Good: min(n, 4)}
	for !t.Open {
		t.Good--
		t.Open = t.Good < 0
	}
	return t.Good
}

// Rows starts with a new struct in each pass of the outer loop.
func Rows(n int64) int64 {
	var bad int64
	for i := int64(0); i < min(n, 3); i++ {
		var t Tally
		for j := int64(0); j < i; j++ {
			t.Mark('!')
		}
		bad += t.Bad
	}
	return bad
}

// Two keeps two structs through two loops.
func Two(s string) int64 {
	var a, b Tally
	for i := 0; i < len(s); i++ {
		a.Mark(s[i])
		if a.Failed() {
			b.Mark('a')
		}
	}
	first := b
	for i := int64(0); i < a.Bad; i++ {
		b.Mark('!')
	}
	return 100*first.Good + 10*b.Bad + b.Good
}

// Fill returns the struct that its loop fills, and Copy its contents.
func Fill(s string) *Tally {
	t := &Tally{}
	for i := 0; i < len(s); i++ {
		t.Mark(s[i])
	}
	return t
}

// Clean reads the result of a function that has such a loop.
func Clean(s string) bool { return !Scan(s) && len(s) < 9 }

func First(s string) bool {
	t := Fill(s)
	return t.Bad == 0 && t.Good > 0
}

type votes struct {
	seen [3]int64
	all  int64
}

func (v *votes) add() { v.all++ }

// Votes changes an array in its struct. It panics for a number without a place.
func Votes(xs []int) int64 {
	var v votes
	for _, x := range xs {
		v.seen[x]++
		v.add()
	}
	return 10*v.seen[1] + v.all
}

type cursor struct {
	data []byte
	at   int
}

func (c *cursor) next() byte { b := c.data[c.at]; c.at++; return b }

// Read calls a method that can panic.
func Read(data []byte) byte {
	c := cursor{data: data}
	var sum byte
	for range 2 {
		sum += c.next()
	}
	return sum
}

// Total stops at the end of the data, before a call that panics.
func Total(data []byte) byte {
	c := cursor{data: data}
	var sum byte
	for c.at < len(c.data) {
		sum += c.next()
	}
	return sum
}

// Number decodes a number with seven bits in each byte, as in package
// encoding/binary. Its loop calls a method of the standard library.
func Number(data []byte) (uint64, error) {
	r := bytes.NewReader(data)
	var n uint64
	for shift := uint(0); shift < 35; shift += 7 {
		b, err := r.ReadByte()
		if err != nil {
			return 0, err
		}
		n |= uint64(b&0x7f) << shift
		if b < 0x80 {
			return n, nil
		}
	}
	return 0, errors.New("too long")
}

// Small uses both results of a function with such a loop.
func Small(data []byte) bool {
	n, err := Number(data)
	return err == nil && n < 100
}

// The remaining functions stay outside the model.

// Swapped does not say which struct a pointer means in the next pass.
func Swapped(n int64) int64 {
	a, b := New(), New()
	for i := int64(0); i < n; i++ {
		a, b = b, a
		a.Mark('a')
	}
	return a.Good
}

// Late enters its loop before it looks at the error.
func Late(n int64) int64 {
	t, err := Open(n)
	for range 3 {
		if err != nil {
			return 0
		}
		t.Mark('a')
	}
	return t.Good
}

// Ignored never looks at the error.
func Ignored(n int64) int64 {
	t, _ := Open(n)
	for range 3 {
		t.Mark('a')
	}
	return t.Good
}

var last *Tally

func Kept(n int64) {
	var t Tally
	for range n {
		t.Mark('a')
		last = &t
	}
}

func (t *Tally) All(s string) {
	for i := 0; i < len(s); i++ {
		t.Mark(s[i])
	}
}

// Whole calls a method with its own loop. Its struct has a field without a model.
func Whole(s string) bool {
	var t Tally
	for range 2 {
		t.All(s)
	}
	return t.Failed()
}

// Unordered reads a field beside a call that changes it.
func Unordered(n int64) int64 {
	var t Tally
	var sum int64
	for range n {
		got, _ := t.Next()
		sum += got
		sum += t.Good + pick(t.Next())
	}
	return sum
}

func pick(n int64, _ bool) int64 { return n }
