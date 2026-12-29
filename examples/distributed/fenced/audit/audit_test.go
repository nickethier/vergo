package audit

import (
	"errors"
	"os"
	"os/exec"
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
	"github.com/nickethier/vergo/pkg/trace"
)

func example(second uint64, acceptOld bool) *Log {
	var log Log
	log.Grant("a", 1)
	log.Learn("a", 1)
	log.Write("a", 1)
	log.Restart()
	log.Grant("b", second)
	log.Learn("b", second)
	log.Write("b", second)
	log.Apply("b", second, true)
	log.Apply("a", 1, acceptOld)
	return &log
}

func TestCausalLinks(t *testing.T) {
	l := example(2, false)
	events := l.Events()
	slices.Reverse(events)
	if _, err := trace.CausalOrder(events); err != nil {
		t.Fatal(err)
	}
	if l.Events()[0].Node != "issuer-0" {
		t.Fatal("snapshot alias")
	}
	// A receive of another token must not attach to the existing send.
	l.Apply("a", 2, false)
	if _, err := trace.CausalOrder(l.Events()); err == nil {
		t.Fatal("matched an unobserved write")
	}
}

func TestRecoveryMonitor(t *testing.T) {
	if _, err := quint.Resolve(); err != nil {
		if !errors.Is(err, exec.ErrNotFound) || os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_QUINT_BIN") != "" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	l := example(2, false)
	cfg := l.Config()
	cfg.Spec = "monitor.qnt"
	events := l.Events()
	slices.Reverse(events)
	report, err := trace.ExecuteMonitor(t, events, cfg)
	// Between the first grant and the last apply the two a events
	// interleave with a chain of five other events in Choose(7,2) ways.
	if err != nil || report.Status != trace.StatusPassed || !report.Exhausted || report.Orders != 21 {
		t.Fatalf("check clean scenario: %+v, %v", report, err)
	}
	if _, err := trace.ExecuteMonitor(t, events[1:], cfg); err == nil {
		t.Fatal("accepted a truncated resource log")
	}
	// Issuance alone cannot stop an older operation. If the delayed
	// packet arrives at the resource first, both writes must succeed.
	var beforeFence Log
	beforeFence.Grant("a", 1)
	beforeFence.Learn("a", 1)
	beforeFence.Write("a", 1)
	beforeFence.Restart()
	beforeFence.Grant("b", 2)
	beforeFence.Learn("b", 2)
	beforeFence.Write("b", 2)
	beforeFence.Apply("a", 1, true)
	beforeFence.Apply("b", 2, true)
	if r, err := trace.ExecuteMonitor(t, beforeFence.Events(), cfg); err != nil || r.Status != trace.StatusPassed || !r.Exhausted {
		t.Fatalf("valid early arrival rejected: %+v, %v", r, err)
	}

	for _, tc := range []struct {
		name string
		log  *Log
		want trace.EventRef
	}{
		{"reused epoch", example(1, false), trace.EventRef{Node: "issuer-1", Seq: 2}},
		{"accepted stale token", example(2, true), trace.EventRef{Node: "resource", Seq: 2}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r, err := trace.ExecuteMonitor(t, tc.log.Events(), cfg)
			if err != nil || r.Status != trace.StatusRefuted || len(r.Witness) == 0 || r.Witness[len(r.Witness)-1] != tc.want {
				t.Fatalf("want refutation at %+v, got %+v, %v", tc.want, r, err)
			}
		})
	}
}
