package conformance

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/itf"
)

func TestTimelineChanges(t *testing.T) {
	tr, err := itf.Parse([]byte(`{"states":[
	  {"log":[1],"peers":{"#set":["a","b"]},"node":{"id":1,"up":true},"m":{"#map":[[1,"x"]]},"s":{"tag":"Idle","value":{"#tup":[]}}},
	  {"log":[1,2],"peers":{"#set":["b","c"]},"node":{"id":1,"up":false},"m":{"#map":[[2,"y"]]},"s":{"tag":"Busy","value":{"#tup":[1,2]}},"mbt::actionTaken":"go"},
	  {"log":[],"peers":{"#set":["b","c"]},"node":{"id":1,"up":false},"m":{"#map":[[2,"y"]]},"s":{"tag":"Busy","value":3},"mbt::actionTaken":"go"},
	  {"log":[],"peers":{"#set":["b","c"]},"node":{"id":1,"up":false},"m":{"#map":[[2,"y"]]},"s":{"tag":"Busy","value":3},"mbt::actionTaken":"wait"}]}`))
	if err != nil {
		t.Fatal(err)
	}
	rows := Timeline(tr, 3)
	for i, want := range []string{
		`log = [1], m = Map(1 -> "x"), node = {id: 1, up: true}, peers = Set("a", "b"), s = Idle`,
		`log[1] = 2, m[1] is removed, m[2] = "y", node.up = false, peers loses "a", peers gains "c", s = Busy(1, 2)`,
		`log = [], s = Busy(3)`,
		``,
	} {
		if rows[i].Changes != want {
			t.Errorf("step %d: %s", i, rows[i].Changes)
		}
	}
	if text := FormatTimeline(rows, "here"); !strings.HasSuffix(text, "3  wait()  (no change)   <-- here") {
		t.Error(text)
	}
}

// A step that picks a long value shows it once.
func TestTimelineNamesLongPicks(t *testing.T) {
	const message = `"from":1,"to":2,"kind":"vote","term":3,"body":"hello"`
	call := func(answered bool) string { return fmt.Sprintf(`{%s,"answered":%t}`, message, answered) }
	step := func(action string, picks string, calls ...string) string {
		return fmt.Sprintf(`{"calls":{"#set":[%s]},"n":{"#set":[1]},"mbt::actionTaken":%q,"mbt::nondetPicks":{%s}}`, strings.Join(calls, ","), action, picks)
	}
	some := func(v string) string { return `"call":{"tag":"Some","value":` + v + `}` }
	tr, err := itf.Parse([]byte(`{"states":[` + strings.Join([]string{
		step("init", ""),
		step("send", some(call(false)), call(false)),
		step("receive", some(call(false)), call(true)),
		step("drop", some(call(true))),
		step("send", "", call(false)),
		step("receive", "", call(true)),
	}, ",") + `]}`))
	if err != nil {
		t.Fatal(err)
	}
	for i, want := range []string{"calls gains call", "call in calls gets answered = true", "calls loses call", "calls gains {", "calls gains {"} {
		if got := Timeline(tr, 5)[i+1].Changes; got != want && !(strings.HasSuffix(want, "{") && strings.HasPrefix(got, want)) {
			t.Errorf("step %d: %s", i+1, got)
		}
	}
}

func TestLongRunSaysTheDifferenceFirst(t *testing.T) {
	f := &Failure{Kind: FailMismatch, Failed: 2, Ran: 9, Fields: []FieldValue{{"commit[2]", "0", "2"}, {"log", "", "[1]"}}}
	first := func(last int) string {
		text, _, _ := strings.Cut(f.Text([]TimelineStep{{Step: last, Action: "go"}}), "\n")
		return text
	}
	if got := first(60); got != "2 of 9 sequences of steps failed. After 60 steps, commit[2] is 0 in the model and 2 in the code. Other parts of the state differ too." {
		t.Error(got)
	}
	if got := first(5); got != "2 of 9 sequences of steps failed. This is the first:" {
		t.Error(got)
	}
}

func TestLongChangesKeepTheShortOnes(t *testing.T) {
	text := joinChanges([]string{"calls gains " + strings.Repeat("x", 500), "term = 2"})
	if !strings.HasPrefix(text, "term = 2, calls gains x") || !strings.HasSuffix(text, "…") {
		t.Fatal(text)
	}
}

func TestTimelineLeavesOutTheMiddle(t *testing.T) {
	var states []string
	for i := range 500 {
		states = append(states, fmt.Sprintf(`{"n":%d}`, i))
	}
	tr, err := itf.Parse([]byte(`{"states":[` + strings.Join(states, ",") + `]}`))
	if err != nil {
		t.Fatal(err)
	}
	rows := Timeline(tr, 450)
	if len(rows) != 100 || rows[19].Step != 19 || rows[20].Step != 371 || rows[99].Step != 450 {
		t.Fatalf("%d rows: %+v", len(rows), rows[18:22])
	}
	text := FormatTimeline(rows, "")
	// Without action names, as in a bounded check, the steps show the states.
	if !strings.Contains(text, "\n   19  n = 19\n  … 351 earlier steps not shown\n  371  n = 371\n") {
		t.Fatal(text)
	}
	if rows := Timeline(tr, 99); len(rows) != 100 || rows[99].Step != 99 {
		t.Fatal(len(rows))
	}
}
