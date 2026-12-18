package main

import (
	"bytes"
	"encoding/json"
	"os"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func replayFixture(t *testing.T) conform.Artifact {
	t.Helper()
	root := verifyFixture(t)
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	writeVerifyFixture(t, manifest.Filename, `version: 1
targets:
  - name: left
    package: .
    func: Left
    contract: Identity.lean
    proof: Left.proof
`)
	file, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	checks, err := verificationPlan(file, nil)
	if err != nil {
		t.Fatal(err)
	}
	e, err := sampleEvidence(root, checks[0])
	if err != nil {
		t.Fatal(err)
	}
	p, err := core.Load(root, ".", "Left")
	if err != nil {
		t.Fatal(err)
	}
	plan, err := conform.NewPlan(checks[0].target, checks[0].check.Platform, p)
	if err != nil {
		t.Fatal(err)
	}
	model, _, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	// Replay must not require the installed generator to know this version.
	e.Generator = conform.GeneratorVersion + 5
	e.Seed = 91
	e.Model = digest([]byte(model))
	x := conform.Case{Version: conform.Version, ID: "user-input", Inputs: []string{"173"}}
	out := conform.Observation{Version: conform.Version, ID: x.ID, Status: core.Returned, Results: []string{"173"}}
	return conform.Artifact{Version: conform.Version, Plan: plan, Evidence: e, Records: []conform.Record{{Case: x, Lean: out, Go: out}}}
}

func TestReplayConformance(t *testing.T) {
	requireLeanForVerify(t)
	a := replayFixture(t)
	name, err := saveMismatch(".", a)
	if err != nil {
		t.Fatal(err)
	}
	original, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	replay := func(args ...string) replayReport {
		t.Helper()
		var b bytes.Buffer
		if err := run(append(append([]string{"replay", "--json"}, args...), name), &b); err != nil {
			t.Fatal(err, b.String())
		}
		var out struct{ Result replayReport }
		if err := json.Unmarshal(b.Bytes(), &out); err != nil {
			t.Fatal(err)
		}
		return out.Result
	}
	r := replay()
	if r.Status != "passed" || len(r.Drift) != 0 || r.Reproduced != 1 || r.Saved != a.Evidence || r.Current.Compared != 1 || r.Historical.Mismatched != 0 {
		t.Fatal(r)
	}
	// A new contract alone invalidates strict replay.
	writeVerifyFixture(t, "Identity.lean", identityContract+"\n")
	if _, _, err := replayModule(".", []string{name}); err == nil || !strings.Contains(err.Error(), "changed contract") {
		t.Fatal(err)
	}
	writeVerifyFixture(t, "Identity.lean", identityContract)
	// Change Go and thus the executable Lean model. Current agreement differs
	// from the old expectation and requires explicit compatible replay.
	writeVerifyFixture(t, "target.go", "package verifyfixture\nfunc Left(x uint64) uint64 {return x+1}\n")
	if _, _, err := replayModule(".", []string{name}); err == nil || !strings.Contains(err.Error(), "allow-drift") {
		t.Fatal(err)
	}
	r = replay("--allow-drift")
	if !slices.Equal(r.Drift, []string{"build", "model"}) || r.Reproduced != 0 || r.Current.Mismatched != 0 || r.Historical.Mismatched != 1 || r.Historical.First.Go.Results[0] != "174" {
		t.Fatal(r)
	}
	writeVerifyFixture(t, "target.go", "package verifyfixture\nfunc Left(x uint32) uint32 {return x}\n")
	if _, _, err := replayModule(".", []string{"--allow-drift", name}); err == nil || !strings.Contains(err.Error(), "incompatible") {
		t.Fatal(err)
	}
	if current, err := os.ReadFile(name); err != nil || !bytes.Equal(current, original) {
		t.Fatal("modified replay input", err)
	}
}

func TestReplayCorrectedFailure(t *testing.T) {
	requireLeanForVerify(t)
	a := replayFixture(t)
	// The old implementation returned 174, against a saved expectation of 173.
	a.Records[0].Go.Results = []string{"174"}
	a.Evidence.Build = digest([]byte("previous implementation"))
	path, err := saveMismatch(".", a)
	if err != nil {
		t.Fatal(err)
	}
	out, _, err := replayModule(".", []string{"-allow-drift", path})
	if err != nil {
		t.Fatal(err)
	}
	r := out.(replayReport)
	if r.Status != "passed" || r.Recorded.Mismatched != 1 || r.Reproduced != 0 || r.Historical.Mismatched != 0 || r.Current.Mismatched != 0 {
		t.Fatal(r)
	}
}

func TestReplayPreflight(t *testing.T) {
	a := replayFixture(t)
	raw, err := json.Marshal(a)
	if err != nil {
		t.Fatal(err)
	}
	trial := func(data []byte, want string, args ...string) {
		t.Helper()
		writeVerifyFixture(t, "replay.json", string(data))
		if _, _, err := replayModule(".", append(args, "replay.json")); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	trial(bytes.Replace(raw, []byte(`"seed":"91"`), []byte(`"seed":null`), 1), "invalid replay header")
	trial(append(raw, '{'), "invalid character")
	trial(bytes.Replace(raw, []byte(`"version":1`), []byte(`"command":"touch unexpected","version":1`), 1), "unknown field", "-allow-drift")
	trial(bytes.Replace(raw, []byte(a.Plan.Platform), []byte("untrusted/host"), 1), "absent", "-allow-drift")
	trial(bytes.Replace(raw, []byte(a.Plan.Target), []byte("unlisted"), 1), "absent", "-allow-drift")
	trial(bytes.Replace(raw, []byte(a.Evidence.Model), []byte("invalid"), 1), "SHA-256", "-allow-drift")
	trial(bytes.Replace(raw, []byte(a.Evidence.Model), []byte(digest([]byte("other model"))), 1), "changed model")
	trial(bytes.Replace(raw, []byte(`"173"`), []byte(`"-1"`), 1), "invalid uint64", "-allow-drift")
}
