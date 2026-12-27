package trace

import (
	"strings"
	"testing"
)

// These tests run Quint once or twice each.
func TestExplainUnsafeEvents(t *testing.T) {
	requireQuint(t)
	events := []CausalEvent{
		{Node: "b", Seq: 1, Send: "m", Event: Event{Tag: "Issue"}},
		{Node: "a", Seq: 1, Receive: "m", Event: Event{Tag: "Redeem"}},
		{Node: "a", Seq: 2, Event: Event{Tag: "Redeem"}},
	}
	r, err := ExecuteMonitor(t, events, MonitorConfig{Spec: "testdata/credits.qnt"})
	if err != nil || r.Status != StatusRefuted {
		t.Fatalf("report = %+v, %v", r, err)
	}
	want := `     start        state = 0
  1  b[1] Issue   state = 1
  2  a[1] Redeem  state = 0
  3  a[2] Redeem  state = -1   <-- safe is false here

The Redeem of node a makes safe in credits.qnt false. It is event 3 of 3. `
	if got := r.failure.Text(r.timeline); !strings.HasPrefix(got, want) {
		t.Fatalf("got\n%s\nwant\n%s", got, want)
	}

	// Without a message between them, b may also come first.
	r, err = ExecuteMonitor(t, []CausalEvent{
		{Node: "a", Seq: 1, Event: Event{Tag: "Issue"}},
		{Node: "b", Seq: 1, Event: Event{Tag: "Redeem"}},
	}, MonitorConfig{Spec: "testdata/credits.qnt", Exhaustive: true, MaxOrders: 2, FinalSeq: map[string]int{"a": 1, "b": 1}})
	if err != nil || r.Status != StatusRefuted {
		t.Fatalf("report = %+v, %v", r, err)
	}
	if got := r.failure.Text(r.timeline); !strings.Contains(got, "1  b[1] Redeem  state = -1") || !strings.Contains(got, "It is number 2 of those") {
		t.Fatal(got)
	}
}

func TestExplainWrongEvents(t *testing.T) {
	requireQuint(t)
	for _, tc := range []struct{ name, spec, module, want string }{
		{"monitor", "testdata/credits.qnt", "", "trace: credits.qnt does not accept the recorded event Isue: Name 'Isue' not found. Check the spelling, and that type Event has it"},
		{"no monitor", counterSpec, "", "module counter in counter.qnt has to define safe"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := ExecuteMonitor(t, []CausalEvent{{Node: "a", Seq: 1, Event: Event{Tag: "Isue"}}}, MonitorConfig{Spec: tc.spec})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error = %v", err)
			}
		})
	}
	rec := NewRecorder()
	rec.Record(add(1, 1))
	rec.Record(Event{Tag: "Add", Value: "one"})
	_, err := Execute(t, rec, Config{Spec: counterSpec})
	if err == nil || !strings.Contains(err.Error(), `counter.qnt does not accept the recorded event Add("one"): Couldn't unify`) {
		t.Fatalf("error = %v", err)
	}
}

func TestExplainCallOrders(t *testing.T) {
	requireQuint(t)
	rec := NewRecorder()
	rec.Record(add(1, 1))
	first, second := rec.Begin(), rec.Begin()
	first(add(1, 2))
	second(add(1, 2))
	r, err := Execute(t, rec, Config{Spec: counterSpec})
	if err != nil || r.Status != StatusRefuted {
		t.Fatalf("report = %+v, %v", r, err)
	}
	got := r.failure.Text(nil)
	for _, want := range []string{
		"The call before this fits the model. Calls whose times overlap can take effect in any order.",
		"time 3 to 5\n", "time 4 to 6\n",
		"The model allows at most 1 of these 2 calls in a row.",
		"After call 2, the state is 2. The next one would be call 3, which the model does not allow.",
		"After call 3, the state is 2. The next one would be call 2, which the model does not allow.",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("no %q in\n%s", want, got)
		}
	}
}
