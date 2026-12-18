package trace

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/quint"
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
		want := make(map[[4]int]bool)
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
							want[order] = true
						}
					}
				}
			}
		}
		count := len(want)
		orders, complete := g.orders(count)
		if !complete || len(orders) != count {
			t.Fatalf("mask %d count %d, got %d (complete %t)", mask, count, len(orders), complete)
		}
		for _, order := range orders {
			if !want[[4]int(order)] {
				t.Fatalf("mask %d unexpected or duplicate order %v", mask, order)
			}
			delete(want, [4]int(order))
		}
		if count > 1 {
			if partial, ok := g.orders(count - 1); ok || !slices.EqualFunc(partial, orders[:count-1], slices.Equal[[]int]) {
				t.Fatalf("mask %d incomplete %v %v", mask, partial, ok)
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
