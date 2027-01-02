package quint

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/goint"
	"github.com/nickethier/vergo/pkg/itf"
)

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
	g := Goint{}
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
			if tr, err := itf.Parse(got.Failure.ITF); err != nil || tr.States[2].Action != "step" {
				t.Fatalf("counterexample: %+v, %v", tr, err)
			}
			saved, err := SaveCounterexample(".", "m.qnt", "m", tc.invariant, "digest", got.Failure)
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
	if _, err := g.CheckBMCObservation(t.Context(), opts("good", 2), "missing"); err == nil || !strings.Contains(err.Error(), "no definition named missing") {
		t.Errorf("missing observation: %v", err)
	}

	writeFile(t, "m.qnt", strings.Replace(strings.Replace(counting, "action step", "action other", 1), "action stop", "action step", 1), 0o600)
	if got, err := g.VerifyBMC(t.Context(), opts("good", 2)); err != nil || !got.Stuck {
		t.Errorf("a model without a step: %+v, %v", got, err)
	}
	writeFile(t, "m.qnt", strings.Replace(strings.Replace(counting, "action step", "action other", 1), "action any_", "action step", 1), 0o600)
	if got, err := g.VerifyBMC(t.Context(), opts("good", 2)); err == nil || !strings.Contains(err.Error(), "bmc_backend: apalache") {
		t.Errorf("a model with endless choices: %+v, %v", got, err)
	}
	if left, err := os.ReadDir(scratch); err != nil || len(left) != 0 {
		t.Errorf("stray files: %v, %v", left, err)
	}
}

// Apalache shares no code with goint beyond the model.
func TestGointAgreesWithApalache(t *testing.T) {
	r, ctx := integrationRunner(t)
	g := Goint{}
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

const gointWitness = `{"#meta":{"description":"Created by goint","format":"ITF","format-description":"https://example.org","source":"m.qnt","status":"observed"},
 "states":[{"#meta":{"index":0},"b":false,"m":{"#map":[]}},{"#meta":{"index":1},"b":true,"m":{"#map":[["a",{"#set":[{"#tup":[{"#bigint":"1"},"a"]},{"#tup":[{"#bigint":"2"},"a"]}]}]]}}],"vars":["b","m"]}`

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

// Every file that goint reads must be in the digest of the spec, with the same
// idea of where a line ends.
func TestGointReadsClosure(t *testing.T) {
	dir := t.TempDir()
	writeFile(t, filepath.Join(dir, "lib.qnt.qnt"), "module lib { pure val k = 1 }", 0o600)
	writeFile(t, filepath.Join(dir, "dep.qnt"), "module dep { pure val d = 2 }", 0o600)
	// The CR ends the comment of an imported file.
	writeFile(t, filepath.Join(dir, "middle.qnt"), "module middle { // x\rimport dep.* from \"./dep\"\r\npure val m = d\r\n}", 0o600)
	spec := writeFile(t, filepath.Join(dir, "m.qnt"), `module m {
 import lib.* from "./lib.qnt"
 import middle.* from "./middle"
 var x: int
 action init = x' = m
 action step = x' = x
 val ok = x == 2 and k == 1
}`, 0o600)
	_, files, err := SpecClosureSHA256(spec)
	if err != nil {
		t.Fatal(err)
	}
	read := map[string]bool{}
	_, err = goint.Load(goint.Spec{File: spec, ReadFile: func(path string) ([]byte, error) {
		read[filepath.Base(path)] = true
		return reader(spec)(path)
	}})
	if err != nil || len(read) != len(files) {
		t.Fatalf("goint reads %v and the digest has %v: %v", read, files, err)
	}
	for name := range read {
		if files[name] == "" {
			t.Errorf("%s is not in the digest", name)
		}
	}
	if r, err := (Goint{}).Simulate(t.Context(), SimOpts{Spec: spec, Invariant: "ok", Samples: 1, MaxSteps: 1}); err != nil || r.Status != "simulated" {
		t.Errorf("%+v, %v", r, err)
	}
}

func TestGointMistakes(t *testing.T) {
	const model = `module m {
 var x: int
 action init = x' = 0
 action step = x' = x + 1
 val good = x >= 0
 val crash = 10 / (x - 1) != 0
}`
	for _, tc := range []struct{ name, from, to, invariant, want string }{
		{"syntax", "x >= 0", "x >=", "good", "m.qnt:"},
		{"type", "x >= 0", `x >= "a"`, "good", "m.qnt:5"},
		{"unused", "val good", "val odd = zork val good", "good", "[QNT404]"},
		{"no init", "action init", "action start", "good", "needs an action named init"},
		{"no step", "action step", "action move", "good", "needs an action named step"},
		{"missing", "", "", "safe", "no val named safe"},
		{"number", "", "", "x", "x must be true or false in every state"},
		{"run", "", "", "crash", "m.qnt:6"},
		{"no initial state", "x' = 0", "all { false, x' = 0 }", "good", "no initial state"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := writeFile(t, filepath.Join(t.TempDir(), "m.qnt"), strings.Replace(model, tc.from, tc.to, 1), 0o600)
			_, err := Goint{}.Simulate(t.Context(), SimOpts{Spec: spec, Invariant: tc.invariant, Samples: 5, MaxSteps: 4, Seed: "1"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Errorf("got %v, want %q", err, tc.want)
			}
		})
	}
}

// A hunt counts its seed up, and every batch must have new runs.
func TestGointSeeds(t *testing.T) {
	seen := map[string]bool{}
	for _, seed := range []string{"1", "2", "3", "3"} {
		gen, err := Goint{}.GenerateMBT(t.Context(), GenerateOpts{Spec: "testdata/steps.qnt", OutDir: t.TempDir(), Traces: 30, MaxSteps: 20, Seed: seed})
		if err != nil || gen.Seed != seed {
			t.Fatalf("%+v, %v", gen, err)
		}
		for _, path := range gen.TraceFiles {
			tr, err := itf.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			seen[tr.ExecutionSHA256()] = true
		}
	}
	// The second time, seed 3 gives the same runs.
	if len(seen) < 80 || len(seen) > 90 {
		t.Errorf("%d different runs, want nearly 90", len(seen))
	}
}

// pkg/go.mod and the version that receipts name must change together.
func TestGointVersion(t *testing.T) {
	data, err := os.ReadFile("../../go.mod")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(data), "github.com/nickethier/goint "+GointVersion+"\n") {
		t.Errorf("pkg/go.mod requires another goint than %s", GointVersion)
	}
}
