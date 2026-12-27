package main

import (
	"strings"
	"testing"
)

// These functions get lists and further interfaces from outside.
const outsideListSource = `package pay

type Part struct {
	Name  string
	Cents int
	Tags  []string
}

type Shelf interface {
	Parts() []Part
	Loose() []*Part
	Codes() []int
	Names() []string
	Raw() []byte
	Next() Shelf
	Others() []Shelf
	Find(name string) ([]Part, error)
	First() Part
}

func Dearest(s Shelf) int {
	most := 0
	for _, p := range s.Parts() {
		most = max(most, p.Cents)
	}
	return most
}

func Loose(s Shelf) int {
	n := 0
	for _, p := range s.Loose() {
		if p != nil && p.Cents > 0 {
			n++
		}
	}
	return n
}

func Priced(s Shelf) []string {
	var out []string
	for _, p := range s.Parts() {
		if p.Cents > 0 {
			out = append(out, p.Name)
		}
	}
	return out
}

func Find(s Shelf, name string) ([]Part, error) {
	ps, err := s.Find(name)
	if err != nil {
		return nil, err
	}
	return ps, nil
}

func Copy(s Shelf) []int { return append([]int(nil), s.Codes()...) }

func Depth(s Shelf) int {
	for i := range 3 {
		if s == nil {
			return i
		}
		s = s.Next()
	}
	return 3
}

func Total(all []Shelf) int {
	n := 0
	for _, s := range all {
		if s != nil {
			n = max(n, len(s.Names()))
		}
	}
	return n
}

type Raw interface{ Raw() []byte }

type Text struct{ b []byte }

func (t Text) Raw() []byte { return t.b }

func FirstLength(all []Raw) int {
	for _, r := range all {
		if b := r.Raw(); len(b) > 0 {
			return len(b)
		}
	}
	return 0
}

func Lengths(all []Raw) int {
	n := 0
	for _, r := range all {
		if r != nil {
			n = max(n, len(r.Raw()))
		}
	}
	return n
}
`

const outsideListTests = `package pay

func RuleDearest(s Shelf) bool     { return Dearest(s) >= 0 }
func RuleLoose(s Shelf) bool       { return Loose(s) >= 0 }
func RuleFind(s Shelf, name string) bool { ps, err := Find(s, name); return err == nil || len(ps) == 0 }
func RuleCopy(s Shelf) bool        { xs := s.Codes(); return len(append([]int{}, xs...)) == len(xs) }
func RuleDepth(s Shelf) bool       { n := Depth(s); return n >= 0 && n <= 3 }
func RuleOthers(s Shelf) bool      { return Total(s.Others()) >= 0 }
func RuleRange(s Shelf) bool       { xs := s.Codes(); return len(xs) == 0 || xs[0] <= 0 || xs[0]-1 < xs[0] }
func RuleKnown(b []byte) bool      { return FirstLength([]Raw{Text{b}}) == len(b) }
func RuleBeside(r Raw, b []byte) bool { return Lengths([]Raw{r, Text{b}}) >= 0 }

// Two calls can return different lists.
func RuleFalseSameLength(s Shelf) bool   { return len(s.Codes()) == len(s.Codes()) }
func RuleFalseSameFirst(s Shelf) bool    { a, b := s.Codes(), s.Codes(); return len(a) == 0 || len(b) == 0 || a[0] == b[0] }
func RuleFalseSameTotal(s Shelf) bool    { return Dearest(s) == Dearest(s) }
func RuleFalseChecked(s Shelf) bool      { return len(s.Codes()) == 0 || len(s.Codes()) > 0 }

// A list can be empty, long, and have any elements.
func RuleFalseEmpty(s Shelf) bool        { return len(s.Names()) > 0 }
func RuleFalseShort(s Shelf) bool        { return len(s.Raw()) < 1000000 }
func RuleFalseElement(s Shelf) bool      { xs := s.Codes(); return len(xs) == 0 || xs[0] >= 0 }
func RuleFalseSorted(s Shelf) bool       { xs := s.Codes(); return len(xs) < 2 || xs[0] <= xs[1] }
func RuleFalseTags(s Shelf) bool         { return len(s.First().Tags) == 0 }
func RuleFalseIndex(s Shelf) bool        { return s.Raw()[0] >= 0 }

// What code from outside returns can be nil, also inside a list.
func RuleFalseNext(s Shelf) bool         { return len(s.Next().Names()) >= 0 }
func RuleFalseNilPart(s Shelf) bool      { ps := s.Loose(); return len(ps) == 0 || ps[0].Cents == ps[0].Cents }
func RuleFalseNilOther(s Shelf) bool     { all := s.Others(); return len(all) == 0 || len(all[0].Names()) >= 0 }
func RuleFalseNilInput(all []Raw) bool   { return FirstLength(all) >= 0 }

// A type that the code knows says nothing about another value beside it.
func RuleFalseBeside(r Raw, b []byte) bool { return Lengths([]Raw{r, Text{b}}) == len(b) }
`

func TestOutsideListRules(t *testing.T) {
	proveRules(t, outsideListSource, outsideListTests, strings.Count(outsideListTests, "\nfunc Rule"))
}
