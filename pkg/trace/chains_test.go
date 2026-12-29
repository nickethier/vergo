package trace

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
)

// For k independent chains of length n, (k*n)! / (n!)^k schedules
// preserve local order. In the paired case both participants finish a
// round before either advances, leaving two possible orders per round.
type chainCase struct {
	name          string
	nodes, length int
	paired        bool
	total, limit  int
}

var chainCases = []chainCase{
	{"single", 1, 64, false, 1, 1},
	{"two", 2, 5, false, 252, 252},
	{"two-short", 2, 5, false, 252, 251},
	{"three", 3, 5, false, 756756, 4096},
	{"paired", 2, 12, true, 4096, 4096},
	{"paired-short", 2, 12, true, 4096, 4095},
}

func (c chainCase) log() ([]CausalEvent, MonitorConfig) {
	var events []CausalEvent
	cfg := MonitorConfig{Spec: "testdata/credits.qnt", Exhaustive: true, MaxOrders: c.limit, FinalSeq: map[string]int{}}
	for i := range c.nodes {
		node := string(rune('a' + i))
		cfg.FinalSeq[node] = c.length
		for seq := 1; seq <= c.length; seq++ {
			events = append(events, CausalEvent{Node: node, Seq: seq, Event: Event{Tag: "Issue"}})
			if c.paired && seq > 1 {
				peer := string(rune('b' - i))
				cfg.Dependencies = append(cfg.Dependencies, Dependency{EventRef{peer, seq - 1}, EventRef{node, seq}})
			}
		}
	}
	return events, cfg
}

func (c chainCase) graph(t testing.TB) *causalGraph {
	t.Helper()
	events, cfg := c.log()
	g, _, err := buildGraph(events, cfg.FinalSeq, cfg.Dependencies)
	if err != nil {
		t.Fatal(err)
	}
	return g
}

func TestCausalChains(t *testing.T) {
	for _, c := range chainCases {
		t.Run(c.name, func(t *testing.T) {
			g := c.graph(t)
			orders, exhausted := g.orders(c.limit)
			if len(orders) != min(c.limit, c.total) || exhausted != (c.limit >= c.total) {
				t.Fatalf("got %d orders exhausted=%t, total=%d cap=%d", len(orders), exhausted, c.total, c.limit)
			}
			// A correct count alone could hide a duplicate and an omission.
			for i, order := range orders {
				if len(order) != len(g.events) || i > 0 && slices.Compare(orders[i-1], order) >= 0 {
					t.Fatalf("short, duplicate or out-of-order schedule %d: %v", i, order)
				}
				// Check the chains directly, independently of the graph edges.
				last := make(map[string]int)
				for pos, id := range order {
					ev := g.events[id]
					if ev.Seq != last[ev.Node]+1 || c.paired && ev.Seq != pos/2+1 {
						t.Fatalf("invalid sequence at %s[%d] in %v", ev.Node, ev.Seq, order)
					}
					last[ev.Node] = ev.Seq
				}
			}
		})
	}
}

func TestCausalChainMonitor(t *testing.T) {
	runner := requireRunner(t)
	// In the faulty log b issues twice then redeems three times. Only the
	// last order (all b before all a) overdraws the balance. This violation
	// occurs in the second batch and later credits repair the final balance.
	for _, tc := range []struct {
		name            string
		limit           int
		thirdRedemption bool
		status          string
	}{
		{"safe", 252, false, StatusPassed},
		{"short", 251, true, StatusInconclusive},
		{"last", 252, true, StatusRefuted},
	} {
		t.Run(tc.name, func(t *testing.T) {
			events, cfg := (chainCase{nodes: 2, length: 5, limit: tc.limit}).log()
			for i, ev := range events {
				if ev.Node == "b" && ev.Seq >= 3 && (ev.Seq < 5 || tc.thirdRedemption) {
					events[i].Event.Tag = "Redeem"
				}
			}
			r, err := executeMonitor(t, runner, events, cfg)
			if err != nil || r.Status != tc.status || r.Orders != tc.limit || r.Exhausted != (tc.status == StatusPassed) {
				t.Fatalf("cap %d: %+v %v", tc.limit, r, err)
			}
			var witness []EventRef
			if tc.status == StatusRefuted {
				witness = []EventRef{{"b", 1}, {"b", 2}, {"b", 3}, {"b", 4}, {"b", 5}}
			}
			checkWitness(t, r, witness)
		})
	}
}

func BenchmarkCausalChains(b *testing.B) {
	for _, c := range chainCases {
		b.Run(c.name, func(b *testing.B) {
			g := c.graph(b)
			size := conformance.ExhaustiveLimits().BatchSize
			b.ReportAllocs()
			for b.Loop() {
				var checked int
				var exhausted bool
				for batch, done := range g.orderBatches(c.limit, size) {
					checked += len(batch)
					exhausted = done
				}
				if checked != min(c.limit, c.total) || exhausted != (c.limit >= c.total) {
					b.Fatal("unexpected frontier")
				}
			}
			b.ReportMetric(float64(min(c.total, c.limit)), "orders/op")
		})
	}
}

// Collect a bounded prefix for enumeration tests and size measurements.
func (g *causalGraph) orders(limit int) ([][]int, bool) {
	for batch, complete := range g.orderBatches(limit, limit) {
		return batch, complete
	}
	panic("missing causal orders")
}
