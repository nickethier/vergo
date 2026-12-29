package trace

import (
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
)

// BenchmarkCausalMonitor includes validation, rendering, version checks,
// every Quint invocation and verdict decoding. Use -benchtime=1x. Go's
// allocation metrics exclude child processes.
func BenchmarkCausalMonitor(b *testing.B) {
	runner := requireRunner(b)
	cases := append(slices.Clone(chainCases),
		chainCase{"last", 2, 5, false, 252, 252},
		chainCase{"early", 3, 5, false, 756756, 4096},
	)
	for _, c := range cases {
		b.Run(c.name, func(b *testing.B) {
			events, cfg := c.log()
			want, orders := StatusPassed, min(c.limit, c.total)
			if c.total > c.limit {
				want = StatusInconclusive
			}
			var witness []EventRef
			switch c.name {
			case "two", "two-short", "last":
				// The third redemption in two-short and last makes only
				// order 252 unsafe, and only at an intermediate prefix.
				for i, ev := range events {
					if ev.Node == "b" && ev.Seq >= 3 && (ev.Seq < 5 || c.name != "two") {
						events[i].Event.Tag = "Redeem"
					}
				}
				if c.name == "last" {
					want = StatusRefuted
					witness = []EventRef{{"b", 1}, {"b", 2}, {"b", 3}, {"b", 4}, {"b", 5}}
				}
			case "early":
				events[0].Event.Tag = "Redeem"
				want, orders = StatusRefuted, 1
				witness = []EventRef{{"a", 1}}
			}

			b.ReportAllocs()
			for b.Loop() {
				r, err := executeMonitor(b, runner, events, cfg)
				if err != nil || r.Status != want || r.Orders != orders ||
					r.Exhausted != (want == StatusPassed) || !slices.Equal(r.Witness, witness) {
					b.Fatalf("unexpected monitor verdict: %+v %v", r, err)
				}
			}
			reportMonitorSize(b, events, cfg, orders)
		})
	}
}

// Re-render outside the timer with a stable package-relative import path.
// Even a failure on the first event submits a whole batch to Quint.
func reportMonitorSize(b *testing.B, events []CausalEvent, cfg MonitorConfig, checked int) {
	b.Helper()
	g, _, err := buildGraph(events, cfg.FinalSeq, cfg.Dependencies)
	if err != nil {
		b.Fatal(err)
	}
	items, _, err := g.render(cfg)
	if err != nil {
		b.Fatal(err)
	}
	dir, err := filepath.Abs(".")
	if err != nil {
		b.Fatal(err)
	}
	header, err := monitorHeader(dir, cfg.Spec, cfg.report().Module)
	if err != nil {
		b.Fatal(err)
	}
	size := conformance.ExhaustiveLimits().BatchSize
	batches := (checked + size - 1) / size
	orders, _ := g.orders(min(cfg.MaxOrders, batches*size))
	total := 0
	for batch := range slices.Chunk(orders, size) {
		total += len(exhaustiveSource(header, items, batch))
	}
	b.ReportMetric(float64(checked), "orders/op")
	b.ReportMetric(float64(batches), "batches/op")
	b.ReportMetric(float64(total), "source-B/op")
}
