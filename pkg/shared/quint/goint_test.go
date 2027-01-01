package quint

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func integrationGoint(t *testing.T) *Goint {
	t.Helper()
	g, err := ResolveGoint()
	if err == nil {
		_, err = g.Version(t.Context())
	}
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_GOINT_BIN") != "" || !errors.Is(err, exec.ErrNotFound) {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	return g
}

const counting = `module m {
 var x: int
 var seen: str -> Set[(int, str)]
 action init = all { x' = 0, seen' = Map() }
 action step = all { x < 3, x' = x + 1, seen' = Map("[ok] No violation found (1 state, up to 1 step, 1s)\n" -> Set((x, "a"))) }
 action stop = all { x > 3, x' = x, seen' = seen }
 action any_ = { nondet n = Int.oneOf() all { x' = n, seen' = seen } }
 val good = x <= 3
 val bad = x < 2
 val hit = x == 2
 val never = x == 9
}`

func TestGoint(t *testing.T) {
	g := integrationGoint(t)
	dir := t.TempDir()
	t.Chdir(dir)
	scratch := t.TempDir()
	t.Setenv("TMPDIR", scratch)
	writeFile(t, "m.qnt", counting, 0o600)
	opts := func(invariant string, steps int) BMCOpts {
		return BMCOpts{Spec: "m.qnt", Main: "m", Invariant: invariant, MaxSteps: steps}
	}
	for _, tc := range []struct {
		invariant string
		steps     int
		status    string
	}{
		{"good", 2, "checked_bounded"}, // The search stops at the bound.
		{"good", 9, "checked_bounded"}, // It has seen every state.
		{"bad", 1, "checked_bounded"},
		{"bad", 2, "refuted"},
		{"good and x < 2", 9, "refuted"},
		{"good, x < 9", 9, "checked_bounded"},
	} {
		got, err := g.VerifyBMC(t.Context(), opts(tc.invariant, tc.steps))
		if err != nil || got.Status != tc.status || got.Stuck || (got.Failure != nil) != (tc.status == "refuted") {
			t.Fatalf("%s in %d steps: %+v, %v", tc.invariant, tc.steps, got, err)
		}
		if got.Failure != nil {
			saved, err := SaveCounterexample(".", "m.qnt", "m", tc.invariant, "digest", "0.35.0", got.Failure)
			if err != nil || saved.Step != 2 || strings.Contains(saved.Rerun, "-backend") {
				t.Fatalf("counterexample: %+v, %v", saved, err)
			}
		}
	}
	for _, tc := range []struct {
		name      string
		max, step int
	}{{"good", 1, 0}, {"hit", 2, 2}, {"hit", 1, -1}, {"never", 2, -1}, {"never", 9, -1}} {
		got, err := g.CheckBMCObservation(t.Context(), opts("good", tc.max), tc.name)
		if err != nil || got.Reached != (tc.step >= 0) || got.Reached && got.Step != tc.step || got.Reached != (got.ITF != nil) {
			t.Fatalf("%s in %d steps: %+v, %v", tc.name, tc.max, got, err)
		}
		// Other machines must get the same witness.
		if strings.Contains(string(got.ITF), dir) {
			t.Errorf("the witness has a directory in it: %s", got.ITF)
		}
	}
	if _, err := g.CheckBMCObservation(t.Context(), opts("good", 2), "missing"); err == nil || !strings.Contains(err.Error(), "'missing' not found") {
		t.Errorf("missing observation: %v", err)
	}

	writeFile(t, "m.qnt", strings.Replace(strings.Replace(counting, "action step", "action other", 1), "action stop", "action step", 1), 0o600)
	if got, err := g.VerifyBMC(t.Context(), opts("good", 2)); err != nil || !got.Stuck {
		t.Errorf("a model without a step: %+v, %v", got, err)
	}
	writeFile(t, "m.qnt", strings.Replace(strings.Replace(counting, "action step", "action other", 1), "action any_", "action step", 1), 0o600)
	if got, err := g.VerifyBMC(t.Context(), opts("good", 2)); err == nil || !strings.Contains(err.Error(), "bmc_backend: apalache") || strings.Contains(err.Error(), "The trace is in") {
		t.Errorf("a model with endless choices: %+v, %v", got, err)
	}
	if left, err := os.ReadDir(scratch); err != nil || len(left) != 0 {
		t.Errorf("stray files: %v, %v", left, err)
	}
}

// Apalache shares no code with goint beyond the model.
func TestGointAgreesWithApalache(t *testing.T) {
	r, ctx := integrationRunner(t)
	g := integrationGoint(t)
	spec := writeFile(t, filepath.Join(t.TempDir(), "m.qnt"), `module m {
 var x: int
 var s: Set[int]
 action init = all { x' = 0, s' = Set() }
 action step = { nondet n = oneOf(1.to(3)) all { x' = x + n, s' = s.union(Set(n)) } }
 val small = x < 7
 observation all_ = s == Set(1, 2, 3)
}`, 0o600)
	for steps := 2; steps <= 3; steps++ {
		opts := BMCOpts{Spec: spec, Main: "m", Invariant: "small", MaxSteps: steps}
		var safety []*BMCResult
		var goals []*BMCObservationResult
		for _, c := range []BoundedChecker{g, r} {
			s, err := c.VerifyBMC(ctx, opts)
			if err != nil {
				t.Fatal(err)
			}
			o, err := c.CheckBMCObservation(ctx, opts, "all_")
			if err != nil {
				t.Fatal(err)
			}
			safety, goals = append(safety, s), append(goals, o)
		}
		if want := map[int]string{2: "checked_bounded", 3: "refuted"}[steps]; safety[0].Status != want || safety[1].Status != want {
			t.Errorf("safety in %d steps: %s and %s", steps, safety[0].Status, safety[1].Status)
		}
		if want := steps == 3; goals[0].Reached != want || goals[1].Reached != want || goals[0].Step != goals[1].Step {
			t.Errorf("observation in %d steps: %+v and %+v", steps, goals[0], goals[1])
		}
	}
}

// fakeGoint prints $OUT, writes $TRACE if it is not empty and exits with $EXIT.
func fakeGoint(t *testing.T, out, trace, exit string) *Goint {
	t.Helper()
	t.Setenv("OUT", out)
	t.Setenv("TRACE", trace)
	t.Setenv("EXIT", exit)
	return &Goint{writeFile(t, filepath.Join(t.TempDir(), "goint"), `#!/bin/sh
for arg; do
 case "$arg" in --out-itf=*) [ -z "$TRACE" ] || printf '%s' "$TRACE" > "${arg#--out-itf=}";; esac
done
printf '%s' "$OUT"
exit "$EXIT"
`, 0700)}
}

const (
	gointSafe   = "[ok] No violation found (4 states, up to 3 steps, 500µs)\nChecked invariants: safe\n"
	gointBound  = "[incomplete] The search stopped at --max-steps=3. No violation so far (4 states, up to 3 steps, 1.2s)\nChecked invariants: safe\n"
	gointUnsafe = "State 0\n  b = true\n\n[violation] safe: false after 0 steps\n\nFound a violation (1 state, up to 0 steps, 1m2.5s)\nThe trace is in x\n"
	gointHit    = "State 0\n  b = true\n\n[observed] hit: true after 1 step\n\nStopped there (2 states, up to 1 step, 500µs)\n"
	gointMiss   = "[not observed] No reachable state satisfies hit (4 states, up to 3 steps, 500µs)\n"
	gointNotYet = "[incomplete] The search stopped at --max-steps=3 (4 states, up to 3 steps, 1.2s)\nObservations not reached so far: hit\n"

	gointWitness = `{"#meta":{"description":"Created by goint","format":"ITF","format-description":"https://example.org","source":"m.qnt","status":"observed"},
 "states":[{"#meta":{"index":0},"b":false,"m":{"#map":[]}},{"#meta":{"index":1},"b":true,"m":{"#map":[["a",{"#set":[{"#tup":[{"#bigint":"1"},"a"]},{"#tup":[{"#bigint":"2"},"a"]}]}]]}}],"vars":["b","m"]}`
)

func TestGointSafetyVerdicts(t *testing.T) {
	opts := BMCOpts{Spec: "m.qnt", Main: "m", Invariant: "safe", MaxSteps: 3}
	for _, tc := range []struct{ name, out, trace, exit, status string }{
		{"safe", gointSafe, "", "0", "checked_bounded"},
		{"bound", gointBound, "", "3", "checked_bounded"},
		{"unsafe", gointUnsafe, witnessITF, "1", "refuted"},
		{"missing trace", gointUnsafe, "", "1", "refuted"},
		{"wrong exit", gointSafe, "", "3", ""},
		{"bound with success", gointBound, "", "0", ""},
		{"violation with success", gointUnsafe, witnessITF, "0", ""},
		{"safe with trace", gointSafe, witnessITF, "0", ""},
		{"other bound", strings.Replace(gointBound, "max-steps=3", "max-steps=30", 1), "", "3", ""},
		{"shallow", strings.Replace(gointBound, "up to 3", "up to 2", 1), "", "3", ""},
		{"out of states", strings.Replace(gointBound, "max-steps=3", "max-states=3", 1), "", "3", ""},
		{"out of memory", strings.Replace(gointBound, "max-steps=3", "max-memory=3", 1), "", "3", ""},
		{"other invariant", strings.Replace(gointSafe, ": safe", ": safer", 1), "", "0", ""},
		{"no invariant", strings.Replace(gointSafe, "Checked invariants: safe\n", "", 1), "", "0", ""},
		{"other violation", strings.Replace(gointUnsafe, "safe:", "other:", 1), witnessITF, "1", ""},
		{"two verdicts", gointSafe + gointSafe, "", "0", ""},
		{"contradiction", gointSafe + "[violation] safe: false after 1 step\n", "", "0", ""},
		{"no statistics", strings.Replace(gointSafe, "4 states", "some states", 1), "", "0", ""},
		{"no states", strings.Replace(gointSafe, "4 states", "0 states", 1), "", "0", ""},
		{"indented", "  " + gointSafe, "", "0", ""},
		{"observation", gointHit, gointWitness, "0", ""},
		{"no answer", "[failure] m.qnt:1:1: [QNT503] Division by zero\n", "", "2", ""},
		{"crash", gointSafe, "", "9", ""},
		{"empty", "", "", "0", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := fakeGoint(t, tc.out, tc.trace, tc.exit).VerifyBMC(t.Context(), opts)
			if (err == nil) != (tc.status != "") || err == nil && got.Status != tc.status {
				t.Fatalf("%+v, %v", got, err)
			}
			if strings.HasPrefix(tc.name, "out of") && !strings.Contains(err.Error(), "did not finish") {
				t.Error(err)
			}
			if tc.status == "refuted" && (got.Failure.captureErr != nil) != (tc.trace == "") {
				t.Errorf("%+v", got.Failure)
			}
		})
	}
	ctx, cancel := context.WithDeadline(t.Context(), time.Now().Add(-time.Second))
	defer cancel()
	if _, err := fakeGoint(t, gointSafe, "", "0").VerifyBMC(ctx, opts); !errors.Is(err, context.DeadlineExceeded) {
		t.Errorf("timeout: %v", err)
	}
}

func TestGointObservationVerdicts(t *testing.T) {
	opts := BMCOpts{Spec: "m.qnt", Main: "m", Invariant: "safe", MaxSteps: 3}
	for _, tc := range []struct {
		name, out, trace, exit string
		ok, reached            bool
	}{
		{"hit", gointHit, gointWitness, "0", true, true},
		{"miss", gointMiss, "", "1", true, false},
		{"not yet", gointNotYet, "", "3", true, false},
		{"missing trace", gointHit, "", "0", false, false},
		{"other length", strings.Replace(gointHit, "up to 1 step,", "up to 2 steps,", 1), gointWitness, "0", false, false},
		{"violation trace", gointHit, strings.Replace(gointWitness, `"observed"`, `"violation"`, 1), "0", false, false},
		{"other goal", strings.Replace(gointHit, "hit", "other", 1), gointWitness, "0", false, false},
		{"other miss", strings.Replace(gointMiss, "hit", "other", 1), "", "1", false, false},
		{"other not yet", strings.Replace(gointNotYet, "hit", "other", 1), "", "3", false, false},
		{"miss with trace", gointMiss, gointWitness, "1", false, false},
		{"out of states", strings.Replace(gointNotYet, "max-steps=3", "max-states=3", 1), "", "3", false, false},
		{"safety", gointSafe, "", "0", false, false},
		{"violation", gointUnsafe, "", "1", false, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := fakeGoint(t, tc.out, tc.trace, tc.exit).CheckBMCObservation(t.Context(), opts, "hit")
			if (err == nil) != tc.ok || err == nil && (got.Reached != tc.reached || tc.reached && (got.Step != 1 || string(got.ITF) != tc.trace)) {
				t.Fatalf("%+v, %v", got, err)
			}
		})
	}
	for _, name := range []string{"", "_", "x,hit", "a::b", "true or hit"} {
		if _, err := fakeGoint(t, gointHit, gointWitness, "0").CheckBMCObservation(t.Context(), opts, name); err == nil {
			t.Errorf("accepted selector %q", name)
		}
	}
}

func TestGointWitness(t *testing.T) {
	if step, err := ValidateGointWitness([]byte(gointWitness), 1); err != nil || step != 1 {
		t.Fatal(step, err)
	}
	if _, err := ValidateGointWitness([]byte(gointWitness), 0); err == nil {
		t.Error("accepted a witness beyond the bound")
	}
	// Neither engine's witness counts as the other's.
	if _, err := ValidateWitnessITF([]byte(gointWitness), nil, 1); err == nil {
		t.Error("accepted a goint witness as Apalache's")
	}
	if _, err := ValidateGointWitness([]byte(witnessITF), 1); err == nil {
		t.Error("accepted an Apalache witness as goint's")
	}
	for _, tt := range []struct{ from, to string }{
		{`"format":"ITF"`, `"format":"other"`},
		{`"observed"`, `"violation"`},
		{`"observed"`, `"observed","extra":"x"`},
		{`"source":"m.qnt",`, ``},
		{`"Created by goint"`, `"Created by someone"`},
		{`"vars":["b","m"]`, `"vars":["b","m"],"loop":0`},
		{`"vars":["b","m"]`, `"vars":["b","b"]`},
		{`"vars":["b","m"]`, `"vars":["b"]`},
		{`"vars":["b","m"]`, `"vars":[]`},
		{`"index":1`, `"index":2`},
		{`"b":true`, `"b":true,"c":true`},
		{`"b":true,`, ``},
		{`"b":true`, `"b":false,"b":true`},
		{`"#bigint":"2"`, `"#bigint":"1"`},
		{`"#bigint":"2"`, `"#bigint":"x"`},
		{`"#tup"`, `"#unserializable"`},
	} {
		raw := strings.Replace(gointWitness, tt.from, tt.to, 1)
		if raw == gointWitness {
			t.Fatalf("missing %s", tt.from)
		}
		if _, err := ValidateGointWitness([]byte(raw), 1); err == nil {
			t.Errorf("accepted %s replaced with %s", tt.from, tt.to)
		}
	}
}

func TestResolveGoint(t *testing.T) {
	t.Setenv("VERGO_HOME", t.TempDir())
	t.Setenv("VERGO_GOINT_BIN", "")
	bin := t.TempDir()
	t.Setenv("PATH", bin)
	if _, err := ResolveGoint(); !errors.Is(err, exec.ErrNotFound) || !strings.Contains(err.Error(), "vergo setup -quint") {
		t.Fatal(err)
	}
	script := func(path, version string) string {
		if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
			t.Fatal(err)
		}
		return writeFile(t, path, "#!/bin/sh\necho "+version+"\n", 0o700)
	}
	find := func(want string) *Goint {
		t.Helper()
		g, err := ResolveGoint()
		if err != nil || g.Bin != want {
			t.Fatalf("%+v, %v; want %s", g, err, want)
		}
		return g
	}
	if v, err := find(script(filepath.Join(bin, "goint"), "goint 0.4.1")).Version(t.Context()); err == nil {
		t.Errorf("accepted version %s", v)
	}
	dir, err := BundledGoint()
	if err != nil {
		t.Fatal(err)
	}
	// Vergo's own copy has the right version, so it comes first.
	if v, err := find(script(BundledGointRunner(dir).Bin, "goint 0.4.0")).Version(t.Context()); err != nil || v != GointVersion {
		t.Error(v, err)
	}
	mine := script(filepath.Join(bin, "mine"), "goint 0.4.0")
	t.Setenv("VERGO_GOINT_BIN", mine)
	find(mine)
}
