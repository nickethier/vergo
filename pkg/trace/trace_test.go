package trace

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
)

const counterSpec = "testdata/counter.qnt"

type addEvent struct {
	N   int `json:"n"`
	Got int `json:"got"`
}

func add(n, got int) Event { return Event{Tag: "Add", Value: addEvent{n, got}} }

// counter is a mutex-protected counter whose Add returns the new total.
type counter struct {
	mu sync.Mutex
	v  int
}

func (c *counter) Add(n int) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.v += n
	return c.v
}

// racyCounter reads and writes under separate critical sections. gap runs
// between them, so concurrent Adds can both read the old value and lose an update.
type racyCounter struct {
	mu  sync.Mutex
	v   int
	gap func()
}

func (c *racyCounter) Add(n int) int {
	c.mu.Lock()
	cur := c.v
	c.mu.Unlock()
	c.gap()
	c.mu.Lock()
	defer c.mu.Unlock()
	c.v = cur + n
	return c.v
}

func requireQuint(t *testing.T) *quint.Runner {
	t.Helper()
	runner, err := quint.Resolve()
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || !errors.Is(err, exec.ErrNotFound) {
			t.Fatalf("Quint unavailable: %v", err)
		}
		t.Skipf("Quint unavailable: %v", err)
	}
	return runner
}

func TestSegmentOpsCutsAtQuiescentPoints(t *testing.T) {
	ops := []Op{
		{ID: 5, Invoke: 8, Return: 9},
		{ID: 1, Invoke: 1, Return: 4},
		{ID: 4, Invoke: 7, Return: 10},
		{ID: 2, Invoke: 2, Return: 3},
		{ID: 3, Invoke: 5, Return: 6},
	}
	segs, overlap := segmentOps(ops)
	var got [][]int
	for _, seg := range segs {
		var ids []int
		for _, op := range seg {
			ids = append(ids, op.ID)
		}
		got = append(got, ids)
	}
	if want := "[[1 2] [3] [4 5]]"; fmt.Sprint(got) != want {
		t.Fatalf("segments = %v, want %s", got, want)
	}
	if overlap != 2 {
		t.Fatalf("overlap = %d, want 2", overlap)
	}
}

func TestSegmentOverlapCountsMultiEventCallOnce(t *testing.T) {
	rec := NewRecorder()
	end := rec.Begin()
	end(Event{Tag: "A"}, Event{Tag: "B"})
	_, overlap := segmentOps(rec.Ops())
	if overlap != 1 {
		t.Fatalf("overlap = %d, want 1", overlap)
	}
}

func TestExecuteFailsClosedOnExcessOverlap(t *testing.T) {
	rec := NewRecorder()
	ends := make([]func(...Event), 4)
	for i := range ends {
		ends[i] = rec.Begin()
	}
	for _, end := range ends {
		end(add(1, 1))
	}
	report, err := execute(t, nil, rec, Config{Spec: counterSpec, MaxOverlap: 3})
	if err == nil || !strings.Contains(err.Error(), "MaxOverlap 3") {
		t.Fatalf("err = %v, want MaxOverlap diagnostic", err)
	}
	if report.Status != StatusError || report.MaxObservedOverlap != 4 || report.FailingSegment != -1 {
		t.Fatalf("report = %+v", report)
	}
}

func TestExecuteRejectsEmptyTraceUnlessAllowed(t *testing.T) {
	if _, err := execute(t, nil, NewRecorder(), Config{Spec: counterSpec}); err == nil {
		t.Fatal("empty trace accepted")
	}
}

func TestQRendering(t *testing.T) {
	type record struct {
		UserID   int
		Name     string `json:"name"`
		Skipped  int    `json:"-"`
		hidden   int
		HTTPCode uint8
	}
	tests := []struct {
		name string
		in   any
		want string
	}{
		{"bool", true, "true"},
		{"string", "a b", `"a b"`},
		{"negative int", int64(-7), "-7"},
		{"max uint64", uint64(math.MaxUint64), "18446744073709551615"},
		{"min int64", int64(math.MinInt64), "-9223372036854775808"},
		{"big", new(big.Int).Lsh(big.NewInt(1), 100), "1267650600228229401496703205376"},
		{"slice", []int{1, 2}, "[1, 2]"},
		{"empty set", Set{}, "Set()"},
		{"set", SetOf("a", "b"), `Set("a", "b")`},
		{"tuple", Tuple{1, "x"}, `(1, "x")`},
		{"map sorted by key", map[string]bool{"b": true, "a": false}, `Map("a" -> false, "b" -> true)`},
		{"struct", record{UserID: 1, Name: "n", Skipped: 9, hidden: 8, HTTPCode: 200}, `{ userID: 1, name: "n", httpCode: 200 }`},
		{"bare event", Event{Tag: "Hang"}, "Hang"},
		{"event with payload", add(1, 2), "Add({ n: 1, got: 2 })"},
		{"event with set", Event{Tag: "Held", Value: SetOf(1, 2)}, "Held(Set(1, 2))"},
		{"pointer", &[]int{3}, "[3]"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := Q(tc.in)
			if err != nil || got != tc.want {
				t.Fatalf("Q(%v) = %q, %v; want %q", tc.in, got, err, tc.want)
			}
		})
	}
}

func TestQRejectsUnrepresentableValues(t *testing.T) {
	var nilBig *big.Int
	for name, in := range map[string]any{
		"float":          1.5,
		"nil":            nil,
		"nil pointer":    nilBig,
		"quote":          `a"b`,
		"backslash":      `a\b`,
		"newline":        "a\nb",
		"one-tuple":      Tuple{1},
		"bad event tag":  Event{Tag: "a b"},
		"empty struct":   struct{}{},
		"chan":           make(chan int),
		"float in event": Event{Tag: "E", Value: 2.5},
	} {
		if got, err := Q(in); err == nil {
			t.Errorf("%s: Q = %q, want error", name, got)
		}
	}
}

func TestBeginSharesOneIntervalAcrossEvents(t *testing.T) {
	rec := NewRecorder()
	end := rec.Begin()
	rec.Record(Event{Tag: "Inside"})
	end(Event{Tag: "CloseBegin"}, Event{Tag: "CloseDone"})
	end(Event{Tag: "Ignored"})
	ops := rec.Ops()
	if len(ops) != 3 {
		t.Fatalf("ops = %+v, want 3", ops)
	}
	inside, first, second := ops[0], ops[1], ops[2]
	if first.Invoke != second.Invoke || first.Return != second.Return || first.ID == second.ID {
		t.Fatalf("multi-event call must share an interval: %+v %+v", first, second)
	}
	if !(first.Invoke < inside.Invoke && inside.Return < first.Return) {
		t.Fatalf("inner record %+v not nested in call %+v", inside, first)
	}
	if first.Event.Tag != "CloseBegin" || second.Event.Tag != "CloseDone" {
		t.Fatalf("event order lost: %+v", ops)
	}
	ops[0].Event.Tag = "mutated"
	if rec.Ops()[0].Event.Tag != "Inside" {
		t.Fatal("Ops must return a copy")
	}
}

func TestWatchdogRecordsPendingForBlockedCall(t *testing.T) {
	rec := NewRecorder()
	release := make(chan struct{})
	timedOut := rec.Watchdog(20*time.Millisecond, func() Event {
		<-release
		return Event{Tag: "Late"}
	}, Event{Tag: "Hang"})
	if !timedOut {
		t.Fatal("Watchdog did not time out")
	}
	close(release)
	time.Sleep(20 * time.Millisecond)
	ops := rec.Ops()
	if len(ops) != 1 || ops[0].Event.Tag != "Hang" || ops[0].Invoke >= ops[0].Return {
		t.Fatalf("ops = %+v, want one Hang op", ops)
	}
	if rec.Watchdog(time.Second, func() Event { return Event{Tag: "Fast"} }, Event{Tag: "Hang"}) {
		t.Fatal("fast call timed out")
	}
	if ops := rec.Ops(); len(ops) != 2 || ops[1].Event.Tag != "Fast" {
		t.Fatalf("ops = %+v", ops)
	}
}

func TestEmitArtifactWritesTraceArtifact(t *testing.T) {
	dir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, dir)
	emitArtifact(t, Report{Status: StatusRefuted, Spec: "s.qnt", SpecSHA256: "abc", Ops: 4, Segments: 2, Diagnosis: "boom", Duration: 1500 * time.Millisecond}, nil, nil)
	arts, err := conformance.ReadDir(dir)
	if err != nil || len(arts) != 1 {
		t.Fatalf("artifacts = %v, %v", arts, err)
	}
	a := arts[0]
	if a.Kind != "trace" || a.Test != t.Name() || a.Status != StatusRefuted || a.Ops != 4 || a.Segments != 2 || a.DurationMS != 1500 || a.Error != "boom" {
		t.Fatalf("artifact = %+v", a)
	}
}

// runRounds drives workers goroutines through rounds of concurrent Adds; each
// round is quiescent, so the trace has at least one segment per round.
func runRounds(rec *Recorder, add func(n int) int, rounds, workers, perWorker int) {
	for range rounds {
		fns := make([]func(), workers)
		for w := range fns {
			fns[w] = func() {
				for range perWorker {
					rec.Do(func() Event {
						got := add(1)
						return Event{Tag: "Add", Value: addEvent{1, got}}
					})
				}
			}
		}
		rec.Concurrently(fns...)
	}
}

func TestCleanCounterIsLinearizable(t *testing.T) {
	requireQuint(t)
	dir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, dir)

	rec := NewRecorder()
	var c counter
	runRounds(rec, c.Add, 8, 3, 2)

	report := Validate(t, rec, Config{Spec: counterSpec})
	if report.Status != StatusPassed || report.Ops != 48 || report.Segments < 8 || report.FailingSegment != -1 {
		t.Fatalf("report = %+v", report)
	}
	arts, err := conformance.ReadDir(dir)
	if err != nil || len(arts) != 1 {
		t.Fatalf("artifacts = %v, %v", arts, err)
	}
	a := arts[0]
	if a.Method != MethodLinearizability || a.Module != "counter" || a.Nodes != 0 || a.MaxOverlap < 1 || a.MaxOverlap != report.MaxObservedOverlap {
		t.Fatalf("linearizability evidence: %+v", a)
	}
	if a.Kind != "trace" || a.Status != StatusPassed || a.Ops != 48 || a.Segments != report.Segments || a.SpecSHA256 == "" || a.QuintVersion == "" {
		t.Fatalf("artifact = %+v", a)
	}
}

func TestLockGapLostUpdateIsRefuted(t *testing.T) {
	requireQuint(t)
	var arrived sync.WaitGroup
	arrived.Add(2)
	barrier := func() {
		arrived.Done()
		arrived.Wait()
		runtime.Gosched()
	}
	c := &racyCounter{gap: barrier}

	rec := NewRecorder()
	rec.Concurrently(
		func() { rec.Do(func() Event { return add(1, c.Add(1)) }) },
		func() { rec.Do(func() Event { return add(1, c.Add(1)) }) },
	)

	report, err := Execute(t, rec, Config{Spec: counterSpec})
	if err != nil {
		t.Fatal(err)
	}
	if report.Status != StatusRefuted || report.FailingSegment != 0 || !strings.Contains(report.Diagnosis, "segment 1 of 1") {
		t.Fatalf("report = %+v, want refuted segment 0", report)
	}
	t.Log(report.Diagnosis)
}

func TestHangingCallIsRefuted(t *testing.T) {
	requireQuint(t)
	rec := NewRecorder()
	var c counter
	rec.Do(func() Event { return add(1, c.Add(1)) })
	release := make(chan struct{})
	t.Cleanup(func() { close(release) })
	if !rec.Watchdog(50*time.Millisecond, func() Event { <-release; return add(1, 0) }, Event{Tag: "Hang"}) {
		t.Fatal("call did not hang")
	}

	report, err := Execute(t, rec, Config{Spec: counterSpec})
	if err != nil {
		t.Fatal(err)
	}
	if report.Status != StatusRefuted || report.FailingSegment != 1 || !strings.Contains(report.Diagnosis, "Hang") {
		t.Fatalf("report = %+v, want refuted segment 1 naming Hang", report)
	}
}

func TestUnfinishedBeginFailsClosed(t *testing.T) {
	rec := NewRecorder()
	rec.Record(add(1, 1))
	_ = rec.Begin() // intentionally never ended
	if rec.Open() != 1 {
		t.Fatalf("Open() = %d, want 1", rec.Open())
	}
	_, err := execute(t, nil, rec, Config{Spec: counterSpec})
	if err == nil || !strings.Contains(err.Error(), "unfinished Begin") {
		t.Fatalf("expected unfinished Begin error, got %v", err)
	}
}

func TestExecuteDetectsInconsistentTotals(t *testing.T) {
	requireQuint(t)
	rec := NewRecorder()
	rec.Record(add(1, 1))
	rec.Record(add(1, 5))
	report, err := Execute(t, rec, Config{Spec: counterSpec, Module: "counter"})
	if err != nil || report.Status != StatusRefuted || report.FailingSegment != 1 {
		t.Fatalf("report = %+v, err = %v", report, err)
	}
}

func TestLinearizabilityRequiresCompleteSearch(t *testing.T) {
	const config = `{"kind":"app","opcode":"Rec","args":[
		{"kind":"str","value":"st"},{"kind":"int","value":1},
		{"kind":"str","value":"done"},{"kind":"app","opcode":"Set","args":[]}
	]}`
	const complete = `{"trace":[{},{"kind":"app","opcode":"Rec","args":[
		{"kind":"str","value":"segment"},{"kind":"int","value":1},
		{"kind":"str","value":"linearized"},{"kind":"int","value":0},
		{"kind":"str","value":"configs"},{"kind":"app","opcode":"Set","args":[` + config + `]}
	]}]}`
	check := func(raw string) error {
		return checkCompletion(&quint.SimResult{Status: "simulated", RawJSON: []byte(raw)}, 1, 1)
	}
	if err := check(complete); err != nil {
		t.Fatal(err)
	}
	for name, raw := range map[string]string{
		"missing trace":    `{}`,
		"short trace":      strings.Replace(complete, `{},`, "", 1),
		"unfinished":       strings.Replace(complete, `"value":1`, `"value":0`, 1),
		"partial":          strings.Replace(complete, `"value":0`, `"value":1`, 1),
		"duplicate name":   strings.Replace(complete, "linearized", "segment", 1),
		"empty frontier":   strings.Replace(complete, config, "", 1),
		"malformed config": strings.Replace(complete, config, "null", 1),
		"missing state":    strings.Replace(complete, `{"kind":"str","value":"st"},{"kind":"int","value":1}`, `{"kind":"str","value":"st"},null`, 1),
		"missing set args": strings.Replace(complete, `,"args":[]`, "", 1),
		"extra key":        strings.Replace(complete, `{"kind":"str","value":"done"}`, `{"kind":"str","value":"extra"},{},{"kind":"str","value":"done"}`, 1),
		"uncollapsed":      strings.Replace(complete, "[]", "[{}]", 1),
		"wrong frontier":   strings.Replace(complete, "Set", "List", 1),
	} {
		if err := check(raw); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
