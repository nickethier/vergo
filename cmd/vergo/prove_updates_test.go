package main

import "testing"

const updateSource = `package shop

import (
	"strconv"
	"strings"
)

// Week counts visits. A day of the week is an index.
type Week struct {
	days [7]int
	all  int
}

func (w Week) Add(day uint) Week {
	w.days[day%7]++
	w.all++
	return w
}

func Hide(card string) string {
	parts := strings.Split(card, "-")
	parts[0] = "****"
	return strings.Join(parts, "-")
}

func Total(cents int64) string { return string(strconv.AppendInt([]byte("total "), cents, 10)) }

func Page(n uint64) string { return string(strconv.AppendUint([]byte("p"), n, 10)) }

func Plain(n int64) string { return string(strconv.AppendInt(nil, n, 10)) }
`

const updateTests = `package shop

import (
	"strconv"
	"strings"
)

func RuleCounted(day uint) bool {
	w := Week{}.Add(day)
	return w.days[day%7] == 1 && w.all == 1
}
func RuleCountedTwice(a, b uint) bool {
	w := Week{}.Add(a).Add(b)
	return w.all == 2 && w.days[a%7] >= 1 && w.days[b%7] >= 1
}
func RuleOtherDays(w Week, a, b uint) bool { return a%7 == b%7 || w.Add(a).days[b%7] == w.days[b%7] }
func RuleHidden(card string) bool          { return strings.HasPrefix(Hide(card), "****") }
func RuleHiddenKeepsLength(card string) bool { return len(Hide(card)) >= 4 }
func RuleTotal(cents int64) bool           { return strings.HasPrefix(Total(cents), "total ") }
func RuleTotalNumber(cents int64) bool     { return Total(cents) == "total "+strconv.FormatInt(cents, 10) }
func RulePage(n uint64) bool               { return strings.HasPrefix(Page(n), "p") }
func RulePlain(n int64) bool               { return Plain(n) == strconv.FormatInt(n, 10) }

func RuleFalseCounted(a, b uint) bool { return Week{}.Add(a).Add(b).days[a%7] == 1 }
func RuleFalseHidden(card string) bool { return strings.HasPrefix(Hide(card), "****-") }
func RuleFalseTotal(cents int64) bool { return len(Total(cents)) < 12 }
`

// Rules about one changed element, and about numbers that are added to a text.
func TestUpdateRules(t *testing.T) {
	proveRules(t, updateSource, updateTests, 12)
}
