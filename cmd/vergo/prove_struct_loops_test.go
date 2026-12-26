package main

import "testing"

// Loops that keep a struct. Each of its fields is a loop variable.
const structLoopSource = `package pay

import "bytes"

type Bid struct{ Who, Price int }

func Highest(bids []Bid) *Bid {
	var top *Bid
	for i := range bids {
		if top == nil || bids[i].Price > top.Price {
			top = &bids[i]
		}
	}
	return top
}

type Tally struct{ Up, Down, Flat int }

func (t *Tally) Add(d int) {
	if d > 0 {
		t.Up++
	} else if d < 0 {
		t.Down++
	} else {
		t.Flat++
	}
}

func Count(ds []int) Tally {
	var t Tally
	for _, d := range ds {
		t.Add(d)
	}
	return t
}

func Skip(data []byte, n int) (byte, error) {
	r := bytes.NewReader(data)
	for i := 0; i < n; i++ {
		if _, err := r.ReadByte(); err != nil {
			return 0, err
		}
	}
	return r.ReadByte()
}
`

const structLoopTests = `package pay

func RuleHighest(bids []Bid, i int) bool {
	return i < 0 || i >= len(bids) || Highest(bids).Price >= bids[i].Price
}
func RuleTally(ds []int) bool { t := Count(ds); return t.Up+t.Down+t.Flat == len(ds) }
func RuleSkip(data []byte, n int) bool {
	_, err := Skip(data, n)
	return n < len(data) || err != nil
}

func RuleFalseTally(ds []int) bool { t := Count(ds); return t.Up+t.Down <= 5 || t.Flat < 3 }
`

func TestStructLoopRules(t *testing.T) {
	proveRules(t, structLoopSource, structLoopTests, 4)
}

// A number that a loop multiplies, and one that is put together from bytes.
const growthSource = `package pay

func Backoff(try int) int {
	d := 50
	for range try {
		d *= 2
	}
	return d
}

func Word(b []byte) int {
	if len(b) < 2 {
		return 0
	}
	return int(b[0])<<8 | int(b[1])
}
`

const growthTests = `package pay

func RuleBackoff(n int) bool   { return n < 0 || n > 10 || Backoff(n) >= 50 && Backoff(n) <= 51200 }
func RuleWord(a, b byte) bool  { return Word([]byte{a, b}) == int(a)*256+int(b) }
func RuleLowWord(b []byte) bool { return Word(b) >= 0 && Word(b) < 65536 }

func RuleFalseBackoff(n int) bool { return n < 0 || Backoff(n) > 0 }
`

func TestGrowthRules(t *testing.T) {
	proveRules(t, growthSource, growthTests, 4)
}
