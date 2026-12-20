package trace

import (
	"context"
	"errors"
	"slices"
	"testing"
)

func TestCountCausalOrders(t *testing.T) {
	for _, c := range chainCases {
		t.Run(c.name, func(t *testing.T) {
			events, cfg := c.log()
			slices.Reverse(events)
			got, err := CountCausalOrders(t.Context(), events, cfg)
			want := OrderCount{min(c.total, c.limit+1), c.total <= c.limit}
			if err != nil || got != want {
				t.Fatalf("got %+v, %v; want %+v", got, err, want)
			}
		})
	}

	// The last bit must represent a real event. Duplicate edges from a
	// message and an explicit dependency still impose just one constraint.
	events, cfg := (chainCase{nodes: 64, length: 1, limit: 4096}).log()
	got, err := CountCausalOrders(t.Context(), events, cfg)
	if err != nil || got != (OrderCount{4097, false}) {
		t.Fatalf("64 independent events: %+v, %v", got, err)
	}
	for i := 1; i < len(events); i++ {
		prev, next := &events[i-1], &events[i]
		next.Send, prev.Receive = next.Node, next.Node
	}
	cfg.Dependencies = slices.Repeat([]Dependency{{EventRef{events[63].Node, 1}, EventRef{events[62].Node, 1}}}, 4096)
	got, err = CountCausalOrders(t.Context(), events, cfg)
	if err != nil || got != (OrderCount{1, true}) {
		t.Fatalf("64 reversed events: %+v, %v", got, err)
	}
	events[63].Send, events[62].Receive = "", ""
	cfg.Dependencies = nil
	got, err = CountCausalOrders(t.Context(), events, cfg)
	if err != nil || got != (OrderCount{64, true}) {
		t.Fatalf("independent last bit: %+v, %v", got, err)
	}
}

// Check all subsets of forward edges on five vertices against brute-force
// permutations. Use a different order for node names and topological rank.
func TestCountCausalOrdersBruteForce(t *testing.T) {
	events, cfg := (chainCase{nodes: 5, length: 1}).log()
	events[1], events[4] = events[4], events[1]
	var edges []Dependency
	for i, a := range events {
		for _, b := range events[i+1:] {
			edges = append(edges, Dependency{EventRef{a.Node, 1}, EventRef{b.Node, 1}})
		}
	}
	// For each permutation record every forward edge it satisfies.
	var compatible []int
	var permute func(int)
	permute = func(i int) {
		if i == len(events) {
			pos := make(map[string]int)
			for j, e := range events {
				pos[e.Node] = j
			}
			mask := 0
			for j, edge := range edges {
				if pos[edge.Before.Node] < pos[edge.After.Node] {
					mask |= 1 << j
				}
			}
			compatible = append(compatible, mask)
			return
		}
		for j := i; j < len(events); j++ {
			events[i], events[j] = events[j], events[i]
			permute(i + 1)
			events[i], events[j] = events[j], events[i]
		}
	}
	permute(0)
	for mask := range 1 << len(edges) {
		cfg.Dependencies = nil
		for i, edge := range edges {
			if mask&(1<<i) != 0 {
				cfg.Dependencies = append(cfg.Dependencies, edge)
			}
		}
		total := 0
		for _, ok := range compatible {
			if ok&mask == mask {
				total++
			}
		}
		for _, limit := range []int{1, max(1, total-1), total, total + 1} {
			cfg.MaxOrders = limit
			got, err := CountCausalOrders(t.Context(), events, cfg)
			want := OrderCount{min(total, limit+1), total <= limit}
			if err != nil || got != want {
				t.Fatalf("mask %d limit %d: got %+v, %v; want %+v", mask, limit, got, err, want)
			}
		}
	}
}

func TestCountCausalOrdersErrors(t *testing.T) {
	events, cfg := (chainCase{nodes: 1, length: 1, limit: 1}).log()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if got, err := CountCausalOrders(ctx, events, cfg); !errors.Is(err, context.Canceled) || got != (OrderCount{}) {
		t.Fatalf("canceled: %+v, %v", got, err)
	}
	for _, edit := range []func(*MonitorConfig){
		func(c *MonitorConfig) { c.Exhaustive = false },
		func(c *MonitorConfig) { c.MaxOrders = 0 },
		func(c *MonitorConfig) { c.MaxOrders = 4097 },
		func(c *MonitorConfig) { c.FinalSeq = nil },
		func(c *MonitorConfig) { c.FinalSeq = map[string]int{"a": 2} },
		func(c *MonitorConfig) { c.Dependencies = []Dependency{{EventRef{"a", 1}, EventRef{"a", 1}}} },
		func(c *MonitorConfig) { c.Dependencies = make([]Dependency, 4097) },
	} {
		bad := cfg
		edit(&bad)
		if got, err := CountCausalOrders(t.Context(), events, bad); err == nil || got != (OrderCount{}) {
			t.Fatalf("expected invalid config, got %+v, %v", got, err)
		}
	}
	events, cfg = (chainCase{nodes: 1, length: 65, limit: 1}).log()
	if got, err := CountCausalOrders(t.Context(), events, cfg); !errors.Is(err, errGraphBudget) || got != (OrderCount{}) {
		t.Fatalf("over budget: %+v, %v", got, err)
	}
}

func BenchmarkCountCausalOrders(b *testing.B) {
	for _, c := range chainCases {
		b.Run(c.name, func(b *testing.B) {
			events, cfg := c.log()
			want := OrderCount{min(c.total, c.limit+1), c.total <= c.limit}
			b.ReportAllocs()
			for b.Loop() {
				got, err := CountCausalOrders(b.Context(), events, cfg)
				if err != nil || got != want {
					b.Fatalf("got %+v, %v; want %+v", got, err, want)
				}
			}
		})
	}
}
