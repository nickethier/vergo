package core_test

import (
	"errors"
	"fmt"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

const timesFixture = "../../testdata/conformance/m102_times"

// timeRecord gives the fields that have a model, in the order of the words.
func timeRecord(kind string, w []uint64) (core.Value, string) {
	var values []core.Value
	var lean []string
	add := func(v core.Value, text string) {
		values, lean = append(values, v), append(lean, text)
	}
	signed := func(i int) { add(coreWord("int", w[i:i+1]), leanWord("int", w[i:i+1])) }
	part := func(kind string, from, to int) { add(timeRecord(kind, w[from:to])) }
	switch kind {
	case "time":
		add(core.Value{Word: w[0]}, fmt.Sprint(w[0]))
		signed(1)
	case "token":
		part("time", 0, 2)
		signed(2)
	case "query":
		part("time", 0, 2)
		part("token", 2, 5)
	case "limiter":
		part("time", 0, 2)
		part("time", 2, 4)
		signed(4)
		add(coreWord("int", w[5:6]), leanWord("int", w[5:6]))
	case "meter":
		add(coreWord("int", w[:1]), leanWord("int", w[:1]))
		add(coreWord("int", w[1:]), leanWord("int", w[1:]))
	case "job":
		add(coreWord("int", w[:1]), leanWord("int", w[:1]))
	}
	return core.Value{Fields: values}, "⟨" + strings.Join(lean, ",") + "⟩"
}

// Compare compiled functions about times with fresh and restored IR and both Lean
// definitions. The words of a time leave out its location. Lean is too slow at checking
// that the two definitions of Time.Add and Time.Sub agree.
func TestTimes(t *testing.T) {
	const pairs = 47
	checkObservations(t, timesFixture, "TestNativeTimes", "times", map[string]observed{
		"Unset":          {"query", []string{"bool"}, pairs},
		"Order":          {"query", []string{"int"}, pairs},
		"Same":           {"query", []string{"bool"}, pairs},
		"Later":          {"query", []string{"time"}, pairs},
		"Extended":       {"query", []string{"token"}, pairs},
		"UTC":            {"query", []string{"time"}, pairs},
		"Local":          {"query", []string{"time"}, pairs},
		"Stamp":          {"query", []string{"time"}, pairs},
		"Token.Deadline": {"token", []string{"time"}, pairs},
		"Expired":        {"query", []string{"bool"}, pairs},
		"Left":           {"query", []string{"int"}, pairs},
		"Periods":        {"query", []string{"int"}, pairs},
		"Query.Renew":    {"query", []string{"query"}, pairs},
		"Limiter.Allow":  {"limiter", []string{"bool", "limiter"}, pairs},
		"Meter.Mean":     {"meter", []string{"int", "meter"}, 3},
		"Job.Reset":      {"job", []string{"job"}, 3},
		"Chained":        {"int", []string{"int"}, 3},
	}, timeRecord, "Expired", "Left", "Periods", "Token.Deadline", "Limiter.Allow")
}

// Every function here depends on something that the model of a time leaves out.
func TestTimeUses(t *testing.T) {
	for name, want := range map[string]string{
		"Identical":  "comparison of time.Time, which has fields that are not modeled",
		"In":         "package variable UTC is not a known constant",
		"IsUTC":      "field loc of type *time.Location is not modeled",
		"Job.Follow": "unsupported local storage or address use",
		"Linked":     "unsupported local storage or address use",
		"Rounded":    "too large for Lean to check",
		"Year":       "field loc of type *time.Location is not modeled",
	} {
		if _, err := core.Load(timesFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// The report names the location, because a caller could expect it in a result.
func TestTimeAssumption(t *testing.T) {
	for _, name := range []string{"Token.Deadline", "Later", "Query.Renew", "Stamp"} {
		text := core.ModelAssumptions([]*core.Program{evalLoad(t, timesFixture, ".", name)})["skipped_fields.time.Time"]
		if !strings.Contains(text, "loc (*time.Location)") || !strings.Contains(text, "It can set them, or copy them") {
			t.Errorf("%s: %q", name, text)
		}
	}
}

// Validate must reject serialized IR that compares times.
func TestTimeBoundary(t *testing.T) {
	p, _ := replayModel(t, evalLoad(t, timesFixture, ".", "UTC"))
	p.Results = []string{"bool"}
	now := &core.Expr{Op: "field", Type: "record:time.Time", Args: []*core.Expr{{Op: "arg", Type: p.Inputs[0]}}}
	p.Entry.Checks = nil
	p.Entry.Values = []*core.Expr{{Op: "==", Type: "bool", Args: []*core.Expr{now, now}}}
	if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "invalid comparison type") {
		t.Fatalf("got %v", err)
	}
}

// The report names the assumption where code asks a time zone for its offset. The
// evaluator knows UTC and the zone of the computer, and refuses to guess the others.
func TestZones(t *testing.T) {
	names := []string{"Time.Hour", "Time.Unix"}
	programs, err := core.LoadTimes(".", names)
	if err != nil {
		t.Fatal(err)
	}
	for i, p := range programs {
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			if _, named := core.ModelAssumptions([]*core.Program{p})["time_zones"]; named != (names[i] == "Time.Hour") {
				t.Errorf("%s: assumption named: %v", names[i], named)
			}
		}
	}
	now := time.Now()
	at := func(location uint64) []core.Value {
		seconds := uint64(now.Unix() - time.Time{}.Unix())
		return []core.Value{{Fields: []core.Value{{}, {Word: seconds}, {Word: location}}}}
	}
	for location, want := range map[uint64]int{0: now.UTC().Hour(), 1: now.UTC().Hour(), 2: now.Hour()} {
		if got, err := core.Eval(programs[0], at(location)); err != nil || got[0].Word != uint64(want) {
			t.Errorf("location %d: want %d, got %v, %v", location, want, got, err)
		}
	}
	if _, err := core.Eval(programs[0], at(3)); !errors.Is(err, core.ErrUnknownCall) {
		t.Errorf("another location: got %v", err)
	}
}
