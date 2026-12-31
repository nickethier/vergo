package main

import "testing"

const insideSource = `package pay

import "errors"

var errShort = errors.New("too short")

// Decode reads the text at off. Its first byte is its length, and ~ab in it
// stands for the byte 16*a+b.
func Decode(msg []byte, off int) ([]byte, int, error) {
	if off < 0 || off >= len(msg) {
		return nil, off, errShort
	}
	n := int(msg[off])
	off++
	if off+n > len(msg) {
		return nil, off, errShort
	}
	text := msg[off : off+n]
	var out []byte
	kept := 0
	for i := 0; i < len(text); i++ {
		if text[i] != '~' {
			continue
		}
		if i+2 >= len(text) {
			return nil, off + i, errShort
		}
		out = append(out, msg[off+kept:off+i]...)
		out = append(out, text[i+1]*16+text[i+2])
		i += 2
		kept = i + 1
	}
	out = append(out, msg[off+kept:off+n]...)
	return out, off + n, nil
}

// Follow copies the parts at off. A byte below 100 is the length of a part, 0 is
// the end, and any other one says where the rest is.
func Follow(msg []byte, off int) ([]byte, bool) {
	var out []byte
	hops := 0
	for {
		if off < 0 || off >= len(msg) {
			return nil, false
		}
		n := int(msg[off])
		off++
		if n == 0 {
			return out, true
		}
		if n >= 100 {
			hops++
			if hops > 10 {
				return nil, false
			}
			off = n - 100
			continue
		}
		if off+n > len(msg) || len(out)+n > 200 {
			return nil, false
		}
		out = append(out, msg[off:off+n]...)
		off += n
	}
}

// FollowWide is Follow, but it goes past the end after nine hops.
func FollowWide(msg []byte, off int) ([]byte, bool) {
	var out []byte
	hops := 0
	for {
		if off < 0 || off >= len(msg) {
			return nil, false
		}
		n := int(msg[off])
		off++
		if n == 0 {
			return out, true
		}
		if n >= 100 {
			hops++
			if hops > 10 {
				return nil, false
			}
			off = n - 100
			continue
		}
		if off+n > len(msg) && hops != 9 || len(out)+n > 200 {
			return nil, false
		}
		out = append(out, msg[off:off+n]...)
		off += n
	}
}

// next finds the start of the part after the one at from. A comma after an odd
// number of escapes does not end it, and neither does one at the end of s.
func next(s string, from int) (int, bool) {
	for i := from; i < len(s)-1; i++ {
		if s[i] != ',' {
			continue
		}
		j := i - 1
		for j >= from && s[j] == '^' {
			j--
		}
		if (i-j)%2 == 0 {
			continue
		}
		return i + 1, false
	}
	return len(s), true
}

func CountParts(s string) int {
	n := 1
	from, end := next(s, 0)
	for !end {
		n++
		from, end = next(s, from)
	}
	return n
}

func Starts(s string) []int {
	out := []int{0}
	from, end := next(s, 0)
	for !end {
		out = append(out, from)
		from, end = next(s, from)
	}
	return out
}

// StartsOnce leaves out a start right after the first six bytes.
func StartsOnce(s string) []int {
	out := []int{0}
	from, end := next(s, 0)
	for !end {
		if from != 6 {
			out = append(out, from)
		}
		from, end = next(s, from)
	}
	return out
}
`

const insideTests = `package pay

func RuleDecodeStaysInsideShortSlices(msg []byte, off int) bool {
	_, end, err := Decode(msg, off)
	return err != nil || end > off && end <= len(msg)
}

func RuleDecodeNeverLonger(msg []byte) bool {
	out, _, err := Decode(msg, 0)
	return err != nil || len(out) < len(msg)
}

func RuleFalseFollowWide(msg []byte, off int) bool {
	out, ok := FollowWide(msg, off)
	return ok || len(out) == 0
}

func RuleFollowNeverLongShortSlices(msg []byte, off int) bool {
	out, ok := Follow(msg, off)
	return ok || len(out) == 0
}

func RuleFalseFollow(msg []byte, off int) bool {
	out, _ := Follow(msg, off)
	return len(out) < 200
}

func RuleCountParts(s string) bool {
	return CountParts(s) == len(Starts(s))
}

func RuleFalseCountParts(s string) bool {
	return CountParts(s) == len(StartsOnce(s))
}
`

// Rules about loops that need facts about numbers before every pass: a pass cuts
// a list, runs another loop, or two loops go on in the same way.
func TestInsideRules(t *testing.T) {
	proveRules(t, insideSource, insideTests, 7)
}
