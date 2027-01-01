package fenced

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// Constrain the real actions to one schedule. Keep the enabling sets so
// an invalid pick can't make a disabled delivery or renewal executable.
func scriptedModel(t *testing.T, steps []string, witness string) string {
	t.Helper()
	src, err := os.ReadFile("verify/fenced.qnt")
	if err != nil {
		t.Fatal(err)
	}
	var dispatch, clients, ids []string
	for i, step := range steps {
		action, pick, _ := strings.Cut(step, ":")
		if i == len(steps)-1 {
			dispatch = append(dispatch, action)
		} else {
			dispatch = append(dispatch, fmt.Sprintf("if (cursor == %d) %s else ", i, action))
		}
		id := "0"
		if action == "deliver" || action == "duplicate" {
			id = pick
		}
		ids = append(ids, id)
		clients = append(clients, fmt.Sprintf("%q", pick))
	}
	setup := fmt.Sprintf(`var cursor: int
  val clientPick = [%s].nth(cursor)
  val packetPick = [%s].nth(cursor)
  action init = all { cursor' = 0,`, strings.Join(clients, ","), strings.Join(ids, ","))
	s := strings.Replace(string(src), "action init = all {", setup, 1)
	for _, set := range []string{"clients", "holders"} {
		s = strings.ReplaceAll(s, set+".oneOf()", set+".filter(c => c == clientPick).oneOf()")
	}
	for _, set := range []string{"net::ids(packets)", "net::ids(ready)"} {
		s = strings.ReplaceAll(s, set+".oneOf()", set+".filter(n => n == packetPick).oneOf()")
	}
	before, rest, ok := strings.Cut(s, "action step =")
	_, after, found := strings.Cut(rest, "val safe =")
	if !ok || !found {
		t.Fatal("missing model dispatcher or invariant")
	}
	return fmt.Sprintf(`%saction step = all {
    cursor' = cursor + 1,
    %s
  }
  observation witness = cursor == %d and (%s)
  val safe =%s`, before, strings.Join(dispatch, ""), len(steps), witness, after)
}

func fencedRunner(t *testing.T) *quint.Runner {
	t.Helper()
	r, err := quint.Resolve()
	if err != nil {
		if errors.Is(err, exec.ErrNotFound) && os.Getenv("VERGO_REQUIRE_QUINT") != "1" && os.Getenv("VERGO_QUINT_BIN") == "" {
			t.Skip(err)
		}
		t.Fatal(err)
	}
	return r
}

// boundedCheckers returns both engines for bounded checks. They share no code
// but the model, so each test expects the same answer of them.
func boundedCheckers(t *testing.T, r *quint.Runner) map[string]quint.BoundedChecker {
	t.Helper()
	checkers := map[string]quint.BoundedChecker{}
	g, err := quint.ResolveGoint()
	switch {
	case err == nil:
		checkers[quint.BackendGoint] = g
	case !errors.Is(err, exec.ErrNotFound) || os.Getenv("VERGO_REQUIRE_QUINT") == "1":
		t.Fatal(err)
	}
	java := "java"
	if r.JavaHome != "" {
		java = filepath.Join(r.JavaHome, "bin", "java")
	}
	if quint.JavaMajor(t.Context(), java, 5*time.Second) >= 21 {
		checkers[quint.BackendApalache] = r
	}
	if len(checkers) == 0 {
		t.Skip("neither goint nor Java 21 is here")
	}
	return checkers
}

func TestRecoveryBMC(t *testing.T) {
	f, err := manifest.Load("../../..")
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(f.Targets, func(target manifest.Target) bool { return target.Name == "fenced-recovery" })
	if i < 0 {
		t.Fatal("missing recovery target")
	}
	target := f.Targets[i]
	const goal = "staleAfterRestart"
	if target.Engine != "quint" || target.Spec != "examples/distributed/fenced/verify/recovery.qnt" ||
		target.Mode != "both" || target.Module != "recovery" || target.Invariant != "safe" ||
		target.MaxSteps != 8 || target.BMCMaxSteps != 0 ||
		!slices.Equal(target.BMCObservations, []string{goal}) || !slices.Equal(target.Observations, target.BMCObservations) {
		t.Fatalf("unexpected recovery contract: %+v", target)
	}
	r := fencedRunner(t)
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	opts := quint.BMCOpts{Spec: "verify/recovery.qnt", Main: target.Module, Invariant: target.Invariant, MaxSteps: 8, RequireSelectors: true}
	for engine, r := range boundedCheckers(t, r) {
		t.Run(engine, func(t *testing.T) {
			opts := opts
			safety, err := r.VerifyBMC(ctx, opts)
			if err != nil || safety.Status != "checked_bounded" || safety.Failure != nil {
				t.Fatalf("safety: %+v, %v", safety, err)
			}
			for _, depth := range []int{7, 8} {
				opts.MaxSteps = depth
				result, err := r.CheckBMCObservation(ctx, opts, goal)
				if err != nil {
					t.Fatal(err)
				}
				t.Logf("depth %d observation took %v", depth, result.Duration)
				if depth == 7 {
					if result.Reached || len(result.ITF) != 0 {
						t.Fatal("unexpected witness at seven")
					}
					continue
				}
				if !result.Reached || result.Step != 8 {
					t.Fatal("missing witness at eight")
				}
				tr, err := itf.Parse(result.ITF)
				if err != nil {
					t.Fatal(err)
				}
				diffs, err := itf.DiffState(tr.States[8].Vars, map[string]any{"high": 2, "down": false, "restarted": true, "pending": itf.Set{}, "nextID": 4, "decisions": []bool{true, true, false}}, nil)
				if err != nil || len(diffs) > 0 {
					t.Fatal(err, diffs)
				}
			}
		})
	}
}

func TestFencedModel(t *testing.T) {
	r := fencedRunner(t)
	const grantA = "acquire:a deliver:1 deliver:2 "
	const eligible = "lease::canGrant(current, msg.src, now, ttl)"
	const accepts = "lease::accepts(high, msg.token)"
	const stale = grantA + "write:a tick tick acquire:b deliver:4 deliver:5 write:b deliver:6 deliver:3"
	const rejected = "high == 2 and rejected == 1 and writes == 1 and staleRejected and not(equalAccepted)"
	for _, tc := range []struct {
		name, schedule, witness, original, mutant string
		want                                      map[string]int
	}{
		{
			"idle", "tick tick tick tick tick " + grantA + "crash restart acquire:b deliver:3",
			`owner == "a" and epoch == 1 and now == 5 and until == 7 and recoveredGrantSeen`,
			eligible, `(msg.src == "b" or ` + eligible + ")",
			map[string]int{"epoch": 2, "now": 5, "until": 7, "a": 1},
		},
		{
			"wall", grantA + "jump acquire:b deliver:3",
			`owner == "a" and epoch == 1 and now == 0 and wall == 3`,
			eligible, "lease::canGrant(current, msg.src, wall, ttl)",
			map[string]int{"epoch": 2, "now": 0, "wall": 3, "a": 1},
		},
		{
			"renewal", grantA + "renew:a duplicate:3 deliver:3 crash restart tick tick deliver:4",
			"duplicateRenewalSeen and recoveredGrantSeen and until == 4 and now == 2",
			"extending and renewed != epoch", "extending",
			map[string]int{"epoch": 1, "now": 2, "until": 6, "protectedUntil": 4, "lastExtension": 1},
		},
		{
			"equal", grantA + "write:a deliver:3 write:a deliver:4",
			"high == 1 and writes == 2 and rejected == 0 and equalAccepted and not(staleRejected)",
			accepts, "msg.token > high",
			map[string]int{"high": 1, "highWater": 1, "writes": 1, "rejected": 1},
		},
		{
			"expired", grantA + "write:a tick tick deliver:3",
			"expiredAccepted and high == 1 and writes == 1 and not(equalAccepted) and not(staleRejected)",
			accepts, "(" + accepts + " and now < until)",
			map[string]int{"now": 2, "until": 2, "high": 0, "highWater": 1, "writes": 0, "rejected": 1},
		},
		{
			"unconditional", stale, rejected,
			accepts, "true",
			map[string]int{"high": 1, "highWater": 2, "writes": 2, "rejected": 0, "expiredWrites": 1},
		},
		{
			"stale", stale, rejected,
			accepts, "msg.token > 0",
			map[string]int{"high": 2, "highWater": 2, "writes": 2, "rejected": 0, "expiredWrites": 1},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
			defer cancel()
			dir := t.TempDir()
			for _, file := range []string{"network.qnt", "fencing.qnt"} {
				body, err := os.ReadFile("../../../specs/" + file)
				if err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, file), body, 0600); err != nil {
					t.Fatal(err)
				}
			}
			steps := strings.Fields(tc.schedule)
			control := strings.ReplaceAll(scriptedModel(t, steps, tc.witness), "../../../../specs/", "./")
			spec := filepath.Join(dir, "fenced.qnt")
			run := func(src, status string) *quint.SimResult {
				t.Helper()
				if err := os.WriteFile(spec, []byte(src), 0600); err != nil {
					t.Fatal(err)
				}
				out, err := r.Simulate(ctx, quint.SimOpts{Spec: spec, Main: "fenced", Invariant: "safe", Samples: 1, MaxSteps: len(steps), Seed: "42"})
				if err != nil {
					t.Fatal(err)
				}
				if out.Status != status {
					t.Fatalf("got %s, want %s", out.Status, status)
				}
				return out
			}
			run(control, "simulated")
			obs, err := r.CheckObservation(ctx, quint.ObservationOpts{Spec: spec, Main: "fenced", Observation: "witness", Samples: 1, MaxSteps: len(steps), Seed: "42"})
			if err != nil || !obs.Reached {
				t.Fatalf("missing control witness: %v", err)
			}
			if strings.Count(control, tc.original) != 1 {
				t.Fatalf("expected a unique mutation site for %q", tc.original)
			}
			mutant := strings.Replace(control, tc.original, tc.mutant, 1)
			if tc.name == "stale" {
				mutant = strings.Replace(mutant, "if (accepted) msg.token else high", "if (accepted) larger(high, msg.token) else high", 1)
			}
			out := run(mutant, "refuted")
			if out.Failure == nil {
				t.Fatal("missing counterexample")
			}
			trace, err := itf.Parse(out.Failure.ITF)
			if err != nil {
				t.Fatal(err)
			}
			if len(trace.States) != len(steps)+1 {
				t.Fatalf("unexpected witness length %d", len(trace.States))
			}
			last := trace.States[len(steps)]
			for field, want := range tc.want {
				if got := count(last, field); got != want {
					t.Errorf("%s: got %d want %d", field, got, want)
				}
			}
			if (tc.name == "idle" || tc.name == "wall") && last.Vars["owner"] != "b" {
				t.Errorf("expected a premature handoff to B: %v", last.Vars)
			}
			if last.Vars["equalAcceptedSeen"] != false || last.Vars["staleRejectedSeen"] != false {
				t.Errorf("mutant incorrectly credited a write witness: %v", last.Vars)
			}
			if tc.name == "equal" {
				// A rejection count alone cannot distinguish these two outcomes.
				obs, err := r.CheckObservation(ctx, quint.ObservationOpts{Spec: spec, Main: "fenced", Observation: "staleRejected", Samples: 1, MaxSteps: len(steps), Seed: "42"})
				if err != nil || obs.Reached {
					t.Fatalf("equal-token rejection must not witness staleRejected: %v", err)
				}
			}
			if last.Vars["badDecision"] != (tc.name != "renewal") {
				t.Errorf("unexpected decision: %v", last.Vars)
			}
		})
	}
}
