package conformance

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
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
