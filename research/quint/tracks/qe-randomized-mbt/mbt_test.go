package qe_test

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"strconv"
	"testing"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/itf"
	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/mbt"
)

const maxSteps = 30

// nTraces is 50 per the study; QE_NTRACES scales it for one-off sensitivity runs.
var nTraces = func() int {
	if v, err := strconv.Atoi(os.Getenv("QE_NTRACES")); err == nil && v > 0 {
		return v
	}
	return 50
}()

var seeds = []int{1, 42}

type variant[S any] struct {
	name string
	mk   func() mbt.Driver[S]
	// expect: true = every seed must catch it, false = no seed may catch it.
	// Expectations are the measured result for seeds 1 and 42; they pin the
	// current Quint/Go behavior and are not a claim about other seeds.
	caught map[int]bool
}

// matrix generates 50 traces once per seed, then replays them in synctest
// bubbles against the clean SUT and every mutant.
func matrix[S any](t *testing.T, fixture, spec, main string, maxSteps int, opt mbt.Options, outcomeField string, goals map[string]func(map[string]any) bool, vs []variant[S]) {
	t.Helper()
	for _, seed := range seeds {
		t.Run(fmt.Sprintf("seed%d", seed), func(t *testing.T) {
			dir := t.TempDir() // all *.itf.json live and die here
			c := mbt.Campaign{Spec: spec, Main: main, Seed: seed, NTraces: nTraces, MaxSteps: maxSteps}
			traces, gen, err := mbt.Generate(c, dir)
			if err != nil {
				t.Fatal(err)
			}
			cov := mbt.Cover(traces, outcomeField)
			t.Logf("MATRIX %s seed=%d gen=%s steps=%d coverage: %s", fixture, seed, gen.Round(time.Millisecond), cov.Total, cov.Histogram())
			t.Logf("MATRIX %s seed=%d outcomes: %s", fixture, seed, cov.OutcomeHistogram())
			names := make([]string, 0, len(goals))
			for g := range goals {
				names = append(names, g)
			}
			slices.Sort(names)
			for _, g := range names {
				t.Logf("MATRIX %s seed=%d goal %s reached in %d/%d traces", fixture, seed, g, mbt.Reaching(traces, goals[g]), len(traces))
			}
			for _, v := range vs {
				rep := mbt.Run(t, traces, v.mk, opt)
				first := "-"
				if rep.First != nil {
					first = fmt.Sprintf("trace=%d step=%d action=%s", rep.First.Trace, rep.First.Step, rep.First.Action)
				}
				t.Logf("MATRIX %s seed=%d variant=%s caught=%d/%d driverErrs=%d first=[%s] caughtBy=%v replay=%s stepsPlayed=%d",
					fixture, seed, v.name, rep.Caught, rep.Traces, rep.DriverErrs, first, rep.CaughtBy,
					rep.ReplayTime.Round(time.Microsecond), rep.StepsPlayed)
				if rep.First != nil {
					t.Logf("  first mismatch: %v", rep.First)
				}
				if rep.DriverErrs != 0 {
					for _, r := range rep.Results {
						if r.Err != nil {
							t.Errorf("%s: driver error: %v", v.name, r.Err)
							break
						}
					}
				}
				if want, ok := v.caught[seed]; ok && nTraces == 50 && (rep.Caught > 0) != want {
					t.Errorf("%s seed %d: caught=%d/%d, expected caught>0 == %t", v.name, seed, rep.Caught, rep.Traces, want)
				}
			}
		})
	}
}

func both(b bool) map[int]bool { return map[int]bool{1: b, 42: b} }

func TestTransferBounded(t *testing.T) {
	d := func(v transfer.Variant) func() mbt.Driver[transferState] {
		return func() mbt.Driver[transferState] { return &transferDriver{variant: v} }
	}
	matrix(t, "C1-transfer-bounded", "specs/transfer.qnt", "transfer_bounded", maxSteps, mbt.Options{}, "ok", transferGoals,
		[]variant[transferState]{
			{"Clean", d(transfer.Clean), both(false)},
			{"LockGapTOCTOU", d(transfer.MutantLockGapTOCTOU), both(false)},
			{"DoubleCommit", d(transfer.MutantDoubleCommit), both(true)},
			{"OverflowKernel", d(transfer.MutantOverflowKernel), both(false)},
		})
}

func TestTransferEdge(t *testing.T) {
	d := func(v transfer.Variant) func() mbt.Driver[transferState] {
		return func() mbt.Driver[transferState] { return &transferDriver{variant: v} }
	}
	matrix(t, "C1-transfer-edge", "specs/transfer.qnt", "transfer_edge", maxSteps, mbt.Options{}, "ok", transferGoals,
		[]variant[transferState]{
			{"Clean", d(transfer.Clean), both(false)},
			{"LockGapTOCTOU", d(transfer.MutantLockGapTOCTOU), both(false)},
			{"DoubleCommit", d(transfer.MutantDoubleCommit), both(true)},
			{"OverflowKernel", d(transfer.MutantOverflowKernel), both(true)},
		})
}

func TestWorkqueue(t *testing.T) {
	d := func(v workqueue.Variant) func() mbt.Driver[queueState] {
		return func() mbt.Driver[queueState] { return &queueDriver{variant: v} }
	}
	matrix(t, "C2-workqueue", "specs/workqueue.qnt", "workqueue", maxSteps, mbt.Options{Observe: queueObserved}, "", queueGoals,
		[]variant[queueState]{
			{"Clean", d(workqueue.Clean), both(false)},
			{"CancelLeak", d(workqueue.MutantCancelLeak), both(false)},
			{"DropOnClose", d(workqueue.MutantDropOnClose), both(true)},
			{"DuplicateOnRetry", d(workqueue.MutantDuplicateOnRetry), both(false)},
		})
}

func TestWorkqueueGuarded(t *testing.T) {
	d := func(v workqueue.Variant) func() mbt.Driver[queueState] {
		return func() mbt.Driver[queueState] { return &queueDriver{variant: v} }
	}
	matrix(t, "C2-workqueue-guarded", "specs/workqueue.qnt", "workqueue_guarded", maxSteps, mbt.Options{Observe: queueObserved}, "", queueGoals,
		[]variant[queueState]{
			{"Clean", d(workqueue.Clean), both(false)},
			{"CancelLeak", d(workqueue.MutantCancelLeak), both(true)},
			{"DropOnClose", d(workqueue.MutantDropOnClose), both(true)},
			{"DuplicateOnRetry", d(workqueue.MutantDuplicateOnRetry), map[int]bool{1: true, 42: false}},
		})
}

func TestLease(t *testing.T) {
	d := func(v lease.Variant) func() mbt.Driver[leaseState] {
		return func() mbt.Driver[leaseState] { return &leaseDriver{variant: v} }
	}
	matrix(t, "C3-lease", "specs/lease.qnt", "lease", maxSteps, mbt.Options{Observe: leaseObserved}, "ok", leaseGoals,
		[]variant[leaseState]{
			{"Clean", d(lease.Clean), both(false)},
			{"UnfencedWrite", d(lease.MutantUnfencedWrite), both(true)},
			{"ZombieRenew", d(lease.MutantZombieRenew), both(true)},
			{"BlindRelease", d(lease.MutantBlindRelease), both(true)},
		})
}

var _ = itf.Canon

func attemptWith(f map[string]any, status string) bool {
	as, _ := f["attempts"].([]any)
	for _, a := range as {
		if m, _ := a.(map[string]any); m["status"] == status {
			return true
		}
	}
	return false
}

func intField(f map[string]any, k string) int64 {
	n, _ := f[k].(json.Number)
	v, _ := n.Int64()
	return v
}

// Goals are scenario predicates over trace states: how many of the 50 traces
// reach each situation a given mutant needs.
var queueGoals = map[string]func(map[string]any) bool{
	"blockedSubmit":        func(f map[string]any) bool { return attemptWith(f, "pending") },
	"canceledWhileBlocked": func(f map[string]any) bool { return attemptWith(f, "canceled") },
	"duplicateRejected":    func(f map[string]any) bool { return attemptWith(f, "duplicate") },
	"closeWithQueued": func(f map[string]any) bool {
		return f["closed"] == true && f["closeReturned"] == false && intField(f, "queued") > 0
	},
}

var transferGoals = map[string]func(map[string]any) bool{
	"committed": func(f map[string]any) bool { m, _ := f["committed"].(map[string]any); return len(m) > 0 },
	"nearMaxB": func(f map[string]any) bool {
		n, _ := f["b"].(json.Number)
		return len(n.String()) >= 20 // 20 digits: initial B seeded near maxUint64
	},
}

var leaseGoals = map[string]func(map[string]any) bool{
	"leaseExpired": func(f map[string]any) bool {
		h, _ := f["held"].(map[string]any)
		return h["has"] == true && f["hasActive"] == false
	},
	"reacquired":            func(f map[string]any) bool { return intField(f, "nextToken") >= 2 },
	"storeMaxTokenAtLeast2": func(f map[string]any) bool { return intField(f, "storeMaxToken") >= 2 },
}
