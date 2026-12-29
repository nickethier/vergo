package trace

import (
	"context"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
)

func TestOrderSensitive(t *testing.T) {
	requireRunner(t)
	events := []CausalEvent{
		{Node: "a", Seq: 1, Event: Event{Tag: "Issue"}},
		{Node: "b", Seq: 1, Event: Event{Tag: "Redeem"}},
	}
	cfg := MonitorConfig{Spec: "testdata/credits.qnt", Exhaustive: true, MaxOrders: 2, FinalSeq: map[string]int{"a": 1, "b": 1}}
	r, err := ExecuteMonitor(t, events, cfg)
	if err != nil || r.Status != StatusRefuted || r.Exhausted || r.Orders != 2 || !slices.Equal(r.Witness, []EventRef{{"b", 1}}) {
		t.Fatalf("violation: %+v, %v", r, err)
	}
	checkWitness(t, r, []EventRef{{"b", 1}})
	cfg.MaxOrders = 1
	r, err = ExecuteMonitor(t, events, cfg)
	if err != nil || r.Status != StatusInconclusive || r.Orders != 1 || r.Exhausted {
		t.Fatalf("budget: %+v, %v", r, err)
	}
	checkWitness(t, r, nil)
	events[0].Send = "m"
	events[1].Receive = "m"
	dir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, dir)
	r = Monitor(t, events, cfg)
	a, err := conformance.ReadDir(dir)
	if err != nil || len(a) != 1 || !a[0].Exhausted || a[0].Orders != 1 || a[0].MaxOrders != 1 || len(a[0].CausalSHA256) != 64 || a[0].CausalSHA256 != r.CausalSHA256 || a[0].Method != MethodCausalExhaustive {
		t.Fatalf("artifact %+v %v", a, err)
	}
	checkWitness(t, r, nil)
	if r.Status != StatusPassed || r.Orders != 1 || !r.Exhausted {
		t.Fatalf("forced order: %+v", r)
	}
}

// Enumerate all permutations independently of the search implementation.
// Four ranked vertices cover all 64 forward-edge subsets, including chains,
// diamonds, disconnected graphs and antichains.
func TestAllSmallDAGs(t *testing.T) {
	events := []CausalEvent{{Node: "a", Seq: 1}, {Node: "b", Seq: 1}, {Node: "c", Seq: 1}, {Node: "d", Seq: 1}}
	for mask := 0; mask < 64; mask++ {
		var edges []Dependency
		bit := 1
		for i, a := range events {
			for _, b := range events[i+1:] {
				if mask&bit != 0 {
					edges = append(edges, Dependency{EventRef{a.Node, 1}, EventRef{b.Node, 1}})
				}
				bit <<= 1
			}
		}
		g, _, err := buildGraph(events, nil, edges)
		if err != nil {
			t.Fatal(err)
		}
		var want [][4]int
		for a := range 4 {
			for b := range 4 {
				for c := range 4 {
					for d := range 4 {
						order := [4]int{a, b, c, d}
						pos := map[string]int{}
						for i, id := range order {
							pos[events[id].Node] = i
						}
						valid := len(pos) == 4
						for _, edge := range edges {
							valid = valid && pos[edge.Before.Node] < pos[edge.After.Node]
						}
						if valid {
							want = append(want, order)
						}
					}
				}
			}
		}
		// Cross several batch boundaries, including limits exactly on a
		// boundary. Decode each packed schedule as Quint would.
		for limit := 1; limit <= len(want)+1; limit++ {
			checked := 0
			var exhausted bool
			for batch, done := range g.orderBatches(limit, 3) {
				if exhausted || len(batch) != min(3, min(limit, len(want))-checked) {
					t.Fatalf("mask %d limit %d unexpected batch %v", mask, limit, batch)
				}
				for _, order := range batch {
					code, err := strconv.Atoi(packOrder(order))
					if err != nil || len(order) != 4 {
						t.Fatalf("bad encoding %v: %v", order, err)
					}
					for _, id := range want[checked] {
						if code%64 != id {
							t.Fatalf("mask %d limit %d order %d: got %v want %v", mask, limit, checked, order, want[checked])
						}
						code /= 64
					}
					checked++
				}
				exhausted = done
			}
			if checked != min(limit, len(want)) || exhausted != (limit >= len(want)) {
				t.Fatalf("mask %d limit %d got %d exhausted=%t, total %d", mask, limit, checked, exhausted, len(want))
			}
		}
	}
}

func TestGraphDeclarations(t *testing.T) {
	events := []CausalEvent{
		{Node: "old", Seq: 1, Send: "m", Event: Event{Tag: "Issue"}},
		{Node: "new", Seq: 1, Event: Event{Tag: "Redeem"}},
		{Node: "new", Seq: 2, Receive: "m", Event: Event{Tag: "Issue"}},
	}
	cfg := MonitorConfig{FinalSeq: map[string]int{"new": 2, "old": 1}, Exhaustive: true, MaxOrders: 10}
	for _, final := range []map[string]int{{}, {"new": 2}, {"new": 2, "old": 1, "lost": 1}, {"new": 3, "old": 1}, {"new": 1, "old": 1}} {
		if _, _, err := buildGraph(events, final, nil); err == nil {
			t.Fatalf("accepted %v", final)
		}
	}
	for _, dep := range []Dependency{
		{EventRef{"x", 1}, EventRef{"old", 1}},
		{EventRef{"old", 1}, EventRef{"new", 3}},
		{EventRef{"new", 2}, EventRef{"old", 1}},
		{EventRef{"new", 2}, EventRef{"new", 2}},
	} {
		if _, _, err := buildGraph(events, cfg.FinalSeq, []Dependency{dep}); err == nil {
			t.Fatalf("accepted %v", dep)
		}
	}
	digest := func(cfg MonitorConfig, n int) string {
		t.Helper()
		g, _, err := buildGraph(events, cfg.FinalSeq, cfg.Dependencies)
		if err != nil {
			t.Fatal(err)
		}
		got, ok := g.orders(n)
		if !ok || len(got) != n {
			t.Fatalf("orders %v %v", got, ok)
		}
		_, h, err := g.render(cfg)
		if err != nil {
			t.Fatal(err)
		}
		return h
	}
	h := digest(cfg, 2)
	slices.Reverse(events)
	if digest(cfg, 2) != h {
		t.Fatal("input permutation changed digest")
	}
	cfg.Dependencies = []Dependency{{EventRef{"old", 1}, EventRef{"new", 1}}}
	h2 := digest(cfg, 1)
	if h2 == h {
		t.Fatal("recovery edge omitted from digest")
	}
	cfg.MaxOrders--
	h3 := digest(cfg, 1)
	if h3 == h2 {
		t.Fatal("limit omitted from digest")
	}
	events[0].Event.Tag = "Redeem"
	if digest(cfg, 1) == h3 {
		t.Fatal("payload omitted from digest")
	}
}

func TestExplorationLimits(t *testing.T) {
	events := []CausalEvent{{Node: "a", Seq: 1, Event: Event{Tag: "Issue"}}}
	f := map[string]int{"a": 1}
	for _, cfg := range []MonitorConfig{
		{MaxOrders: 1}, {Exhaustive: true, MaxOrders: 1}, {Exhaustive: true, FinalSeq: f}, {Exhaustive: true, FinalSeq: f, MaxOrders: 4097},
	} {
		r, err := executeMonitor(t, nil, events, cfg)
		if err == nil || r.Status != StatusError {
			t.Fatalf("accepted config %+v", cfg)
		}
	}
	cfg := MonitorConfig{FinalSeq: f, Exhaustive: true, MaxOrders: 1}
	events[0].Event.Value = strings.Repeat("a", 1<<20)
	for _, log := range [][]CausalEvent{events, make([]CausalEvent, 65)} {
		r, err := executeMonitor(t, nil, log, cfg)
		if err != nil || r.Status != StatusInconclusive || r.Exhausted || r.Orders != 0 {
			t.Fatalf("budget %+v %v", r, err)
		}
	}
}

func TestBatchBoundary(t *testing.T) {
	requireRunner(t)
	// 6! / (2! 2!) = 180 orders. Exactly 30 begin with the only
	// redemption and are unsafe, all in the second batch.
	var events []CausalEvent
	for _, node := range []string{"a", "b", "c", "d"} {
		tag := "Issue"
		if node == "d" {
			tag = "Redeem"
		}
		events = append(events, CausalEvent{Node: node, Seq: 1, Event: Event{Tag: tag}})
		if node == "a" || node == "b" {
			events = append(events, CausalEvent{Node: node, Seq: 2, Event: Event{Tag: tag}})
		}
	}
	cfg := MonitorConfig{Spec: "testdata/credits.qnt", FinalSeq: map[string]int{"a": 2, "b": 2, "c": 1, "d": 1}, Exhaustive: true, MaxOrders: 151}
	r, err := ExecuteMonitor(t, events, cfg)
	if err != nil || r.Status != StatusRefuted || r.Exhausted || r.Orders != 151 || !slices.Equal(r.Witness, []EventRef{{"d", 1}}) {
		t.Fatalf("violation: %+v, %v", r, err)
	}
}

func TestMonitorRejectsTruncatedOrContradictoryVerdict(t *testing.T) {
	const st = `{"kind":"app","opcode":"Rec","args":[{"kind":"str","value":"prefixes"},{"kind":"int","value":2}]}`
	other := strings.ReplaceAll(st, "2", "1")
	for _, states := range []string{st, st + "," + other, other + "," + st, st + "," + st + "," + st} {
		if _, err := monitorCount(&quint.SimResult{Status: "simulated", RawJSON: []byte(`{"trace":[` + states + `]}`)}, 2); err == nil {
			t.Errorf("accepted %s", states)
		}
	}
}

func TestCanceledExploration(t *testing.T) {
	c := chainCase{nodes: 3, length: 5, limit: 4096}
	_, cfg := c.log()
	g := c.graph(t)
	items, _, err := g.render(cfg)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	r, err := g.exhaustive(ctx, nil, t.TempDir(), items, cfg.report())
	if err != nil || r.Status != StatusInconclusive || r.Orders != 0 || r.Exhausted || r.Diagnosis != context.Canceled.Error() {
		t.Fatalf("canceled: %+v, %v", r, err)
	}
}

func TestCausalPackedSchedule(t *testing.T) {
	runner := requireRunner(t)
	// Verify every digit across the Go/Quint boundary, including index 63
	// and a final index zero that has no representation in the integer.
	events, cfg := (chainCase{nodes: 64, length: 1, limit: 1}).log()
	cfg.Spec = "testdata/positions.qnt"
	for i := range events {
		events[i].Event = Event{Tag: "Position", Value: 63 - i}
		if i > 0 {
			events[i].Send = events[i].Node
			events[i-1].Receive = events[i].Node
		}
	}
	r, err := executeMonitor(t, runner, events, cfg)
	if err != nil || r.Status != StatusPassed || r.Orders != 1 || !r.Exhausted {
		t.Fatalf("packed schedule: %+v %v", r, err)
	}
}
