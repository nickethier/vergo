package main

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const visitsSource = `package pay

import (
	"slices"
	"time"
)

type Visit struct {
	Room int
	At   time.Time
}

func InOrder(times []time.Time) bool { return slices.IsSortedFunc(times, time.Time.Compare) }

func VisitsInOrder(visits []Visit) bool {
	return slices.IsSortedFunc(visits, func(a, b Visit) int { return a.At.Compare(b.At) })
}

// Next is the first of the times that is not before now.
func Next(times []time.Time, now time.Time) (time.Time, bool) {
	i, _ := slices.BinarySearchFunc(times, now, time.Time.Compare)
	if i == len(times) {
		return time.Time{}, false
	}
	return times[i], true
}

// Before counts the visits before now.
func Before(visits []Visit, now time.Time) int {
	low, high := 0, len(visits)
	for low < high {
		middle := low + (high-low)/2
		if visits[middle].At.Before(now) {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return low
}

func Plan(times []time.Time, t time.Time) []time.Time {
	i, _ := slices.BinarySearchFunc(times, t, time.Time.Compare)
	return slices.Insert(times, i, t)
}
`

const visitsTests = `package pay

import "time"

func RuleNextIsFirstTimeOrder(times []time.Time, now time.Time, i int) bool {
	next, ok := Next(times, now)
	if !InOrder(times) || i < 0 || i >= len(times) || times[i].Before(now) {
		return true
	}
	return ok && !next.After(times[i])
}
func RuleBeforeCountsTimeOrder(visits []Visit, now time.Time, i int) bool {
	return !VisitsInOrder(visits) || i < 0 || i >= len(visits) || visits[i].At.Before(now) == (i < Before(visits, now))
}
func RulePlanInOrderTimeOrder(times []time.Time, t time.Time) bool {
	return !InOrder(times) || InOrder(Plan(times, t))
}

// The search returns such a place in any list.
func RuleNextNotBefore(times []time.Time, now time.Time) bool {
	next, ok := Next(times, now)
	return !ok || !next.Before(now)
}

// Wrong if two visits are at the same time.
func RuleFalseBefore(visits []Visit, now time.Time, i int) bool {
	return !VisitsInOrder(visits) || i < 1 || i >= len(visits) || visits[i].At.After(now) == (i > Before(visits, now))
}

// Wrong if the last time is now.
func RuleFalseNext(times []time.Time, now time.Time, i int) bool {
	next, _ := Next(times, now)
	if !InOrder(times) || i < 0 || i >= len(times) || times[i].Before(now) {
		return true
	}
	return next.After(now) || i < 3
}
`

// A rule about a sorted list of times depends on an order of all of them, and
// the report says so.
func TestTimeOrderRules(t *testing.T) {
	proveRules(t, visitsSource, visitsTests, 6)
}

func TestInputTimes(t *testing.T) {
	at := core.RenderValue{GoType: "time.Time", LeanType: "T", Valid: "Vergo.Time.Valid"}
	list := func(v core.RenderValue) core.RenderValue {
		return core.RenderValue{GoType: "[]" + v.GoType, LeanType: "List (" + v.LeanType + ")", Element: &v}
	}
	visit := core.RenderValue{GoType: "Visit", LeanType: "V", Fields: []core.RenderBinder{
		{Name: "room", Value: core.RenderValue{GoType: "int", LeanType: "Int"}}, {Name: "at", Value: at}, {Name: "until", Value: at},
	}}
	root := core.RenderInterface{Binders: []core.RenderBinder{
		{Name: "times", Value: list(at)}, {Name: "visits", Value: list(visit)}, {Name: "now", Value: at}, {Name: "n", Value: visit.Fields[0].Value},
	}}
	want := "times ++ (visits.flatMap fun vergo_t0 => [vergo_t0.at] ++ [vergo_t0.until]) ++ [now]"
	if got := joinTimes(root.Binders, "", 0).list; got != want {
		t.Errorf("got %s", got)
	}
	root.Adapter = "fuel-step"
	root.Binders = append(root.Binders, core.RenderBinder{Name: "fuel", Padding: true})
	contract, err := ruleContract(root, ruleRestrictions{times: true}, clockReadings{})
	if err != nil || !contract.emitted.times || strings.Count(contract.source, "∈ ("+want+")") != 3 || !strings.Contains(contract.source, " →\n  ∃ fuel, ") {
		t.Fatalf("%v: %s", err, contract.source)
	}
}
