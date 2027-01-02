package quint

import (
	"context"
	"errors"
	"path/filepath"
	"strings"
	"testing"
)

func TestTemporalScheduler(t *testing.T) {
	ctx, g := t.Context(), Goint{}
	for _, c := range []struct{ property, step, status string }{{"healthy", "", "no_violation"}, {"faulty", "mutant", "refuted"}} {
		got, err := g.VerifyTemporal(ctx, TemporalOpts{Spec: "testdata/scheduler.qnt", Temporal: c.property, Step: c.step})
		if err != nil || got.Status != c.status || got.DistinctStates != 4 || got.SpecSHA256 == "" || got.GointVersion != GointVersion || !strings.Contains(got.Formula, "weakFair("+got.Step+", (done, turn))") {
			t.Fatalf("%v: %+v", err, got)
		}
		if c.step == "" && (got.LoopTo != nil || got.Witness != "" || len(got.Warnings) != 0) {
			t.Fatalf("unexpected details: %+v", got)
		}
		if c.step == "mutant" && (got.LoopTo == nil || *got.LoopTo != 0 || !strings.Contains(got.Witness, "State 1, after pass")) {
			t.Fatalf("unexpected cycle: %s", got.Witness)
		}
	}
}

func TestTemporalRefusals(t *testing.T) {
	g := Goint{}
	opts := TemporalOpts{Spec: "testdata/scheduler.qnt", Temporal: "healthy"}
	for _, name := range []string{"", "a,b", "../main", "healthy or true", "missing", "done", "step"} {
		opts.Temporal = name
		if res, err := g.VerifyTemporal(t.Context(), opts); err == nil || res.Status != "incomplete" {
			t.Errorf("accepted %q", name)
		}
	}
	opts.Temporal = "healthy"
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if res, err := g.VerifyTemporal(ctx, opts); !errors.Is(err, context.Canceled) || res.Status != "incomplete" {
		t.Errorf("%+v, %v", res, err)
	}
}

func TestTemporalWarnings(t *testing.T) {
	spec := writeFile(t, filepath.Join(t.TempDir(), "m.qnt"), `module m {
 var x: int
 action init = x' = 0
 action up = all { x < 3, x' = x + 1 }
 action gone = all { x < 0, x' = 9 }
 action step = any { up, gone }
 temporal hollow = weakFair(up, x).and(always(eventually(x == 0))) implies false
 temporal stays = always(x == 0)
}`, 0o600)
	stuck, err := Goint{}.VerifyTemporal(t.Context(), TemporalOpts{Spec: spec, Step: "gone", Temporal: "stays"})
	if err != nil || stuck.Status != "no_violation" || len(stuck.Warnings) != 1 || !strings.Contains(stuck.Warnings[0], "no step is possible") {
		t.Errorf("%+v, %v", stuck, err)
	}
	rises, err := Goint{}.VerifyTemporal(t.Context(), TemporalOpts{Spec: spec, Temporal: "stays"})
	if err != nil || rises.Status != "refuted" || rises.LoopTo == nil || !strings.Contains(rises.Witness, "stays in state 1 forever") {
		t.Errorf("%+v, %v", rises, err)
	}
}
