package mbt

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

func replayConfig[S any](cfg Config[S], target, test, digest string) conformance.ReplayResult {
	return conformance.ReplayResult{
		Target: target, Test: test, SpecSHA256: digest, Module: cfg.Module,
		Invariant: cfg.Invariant, Observe: slices.Clone(cfg.Observe),
		RegressionsDir: cfg.RegressionsDir, TracesDir: cfg.TracesDir,
	}
}

func moduleRoot() (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir, nil
		} else if !os.IsNotExist(err) {
			return "", err
		}
		if dir == filepath.Dir(dir) {
			return "", errors.New("no go.mod found, configure SaveFailureDir")
		}
		dir = filepath.Dir(dir)
	}
}

func persistFailure[S any](t *testing.T, cfg Config[S], report *Report, result TraceResult, tr itf.NamedTrace, generated bool) error {
	t.Helper()
	if !cfg.autoSave && cfg.SaveFailureDir == "" {
		return nil
	}
	data, err := os.ReadFile(tr.Path)
	if err != nil {
		return err
	}
	if fmt.Sprintf("%x", sha256.Sum256(data)) != tr.SHA256 {
		return errors.New("failing trace changed after replay")
	}
	if dir := cfg.SaveFailureDir; dir != "" {
		// Explicit destinations retain the original bytes.
		if err := os.MkdirAll(dir, 0700); err != nil {
			return err
		}
		f, err := os.CreateTemp(dir, "failure-*.itf.json")
		if err != nil {
			return err
		}
		_, writeErr := f.Write(data)
		if err := errors.Join(writeErr, f.Close()); err != nil {
			_ = os.Remove(f.Name())
			return err
		}
		report.FailurePath = f.Name()
	} else {
		root, err := moduleRoot()
		if err != nil {
			return err
		}
		// An existing annotation belongs to the original case. Never relabel it
		// with the current campaign seed, target or model on a replay failure.
		if _, annotated := tr.Trace.Meta["vergo"]; !annotated {
			p := replayConfig(cfg, os.Getenv(conformance.EnvTarget), t.Name(), report.SpecSHA256).Identity()
			if generated {
				p.Seed = report.Seed
			}
			data, err = conformance.AnnotateTrace(data, p, 0)
			if err != nil {
				return err
			}
		}
		name, err := quint.WriteFailure(root, "mbt", "itf.json", data)
		if err != nil {
			return err
		}
		report.FailurePath, err = filepath.Rel(root, name)
		if err != nil {
			return err
		}
	}
	if result.Mismatch != nil {
		report.Timeline = conformance.MismatchTimeline(tr.Trace, result.Mismatch.Step)
		if os.Getenv(conformance.EnvArtifactDir) == "" {
			t.Log(conformance.FormatTimeline(report.Timeline))
		}
	}
	t.Logf("saved failing MBT trace %s (step %d) to %s", result.Name, result.Steps, report.FailurePath)
	return nil
}

// The CLI selects a manifest test. Skip the rest of the campaign test after
// the single diagnostic replay so campaign-only assertions cannot run.
func replayOverride[S any](t *testing.T, cfg Config[S]) (Report, bool) {
	t.Helper()
	dir := os.Getenv(conformance.ReplayEnv)
	if dir == "" {
		return Report{}, false
	}
	if os.Getenv(conformance.EnvArtifactDir) != "" {
		t.Fatal("diagnostic replay forbidden during verification")
	}
	raw, err := os.ReadFile(filepath.Join(dir, "request.json"))
	if err != nil {
		t.Fatal(err)
	}
	var req conformance.ReplayRequest
	if err := json.Unmarshal(raw, &req); err != nil {
		t.Fatal(err)
	}
	if req.Test != t.Name() {
		t.Fatalf("expected mbt.Run in %s, got %s", req.Test, t.Name())
	}
	r, err := diagnoseTrace(t, cfg, req)
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	f, err := os.OpenFile(filepath.Join(dir, "result.json"), os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		t.Fatal(err)
	}
	_, writeErr := f.Write(data)
	if err := errors.Join(writeErr, f.Close()); err != nil {
		t.Fatal(err)
	}
	t.Skip("diagnostic replay only")
	return Report{}, true
}

func (p CampaignPlan) inspection() *conformance.CampaignPlan {
	gates := make([]conformance.GatePlan, len(p.Gates))
	for i, g := range p.Gates {
		gates[i] = conformance.GatePlan{Name: g.Name, Scope: string(g.Scope), MinTraces: g.MinTraces}
	}
	return &conformance.CampaignPlan{
		Spec: p.Spec, Module: p.Module, Invariant: p.Invariant,
		RegressionsDir: p.RegressionsDir, TracesDir: p.TracesDir,
		Traces: p.Traces, MaxSamples: p.MaxSamples, MaxSteps: p.MaxSteps, Seed: p.Seed,
		Synctest: p.Synctest, AllowZeroSteps: p.AllowZeroSteps,
		Observe: append([]string{}, p.Observe...), Gates: gates,
	}
}

func diagnoseTrace[S any](t *testing.T, cfg Config[S], req conformance.ReplayRequest) (conformance.ReplayResult, error) {
	t.Helper()
	r := replayConfig(cfg, req.Target, t.Name(), "")
	if req.Campaign && !req.Inspect || req.Inspect && (len(req.Trace) != 0 || req.Budget != 0) {
		return r, errors.New("invalid MBT inspection request")
	}
	if req.Campaign {
		plan, err := Plan(cfg)
		if err != nil {
			return r, err
		}
		r.Campaign = plan.inspection()
	}
	if cfg.Spec != "" {
		digest, _, err := quint.SpecClosureSHA256(cfg.Spec)
		if err != nil {
			return r, err
		}
		r.SpecSHA256 = digest
	}
	if req.Inspect {
		r.Status = "inspected"
		return r, nil
	}
	tr, err := itf.Parse(req.Trace)
	if err != nil {
		return r, err
	}
	if len(tr.States) < 2 && !cfg.AllowZeroSteps {
		return r, errors.New("MBT replay requires at least one transition")
	}
	saved, err := conformance.CheckBinding(tr, r)
	if err != nil {
		return r, err
	}
	p := r.Identity()
	if saved != nil {
		r.Annotated = true
		p.Seed = saved.Seed
	}
	r.Steps = len(tr.States) - 1
	res := replayTrace(t, "replay", "", 0, tr, cfg)
	r.Executed = res.Steps
	if res.DriverErr != nil {
		return r, errors.New(res.DriverErr.String())
	}
	if res.Mismatch == nil {
		if req.Budget > 0 {
			return r, errors.New("cannot shrink a passing execution")
		}
		r.Status = "passed"
		return r, nil
	}
	r.Status = "diverged"
	r.Diagnosis = res.Mismatch.String()
	if req.Budget == 0 {
		return r, nil
	}

	// Prefixes of a valid model trace remain valid. For interior changes
	// generate fresh schedules with Quint instead of splicing stale states.
	best, raw := res.Steps, []byte(req.Trace)
	reproduces := func(other TraceResult) bool {
		m, w := other.Mismatch, res.Mismatch
		return other.DriverErr == nil && m != nil && m.Action == w.Action &&
			m.Picks.String() == w.Picks.String() && slices.Equal(m.Diffs, w.Diffs)
	}
	repeat, err := itf.Parse(req.Trace)
	if err != nil {
		return r, err
	}
	if got := replayTrace(t, "replay", "", 0, repeat, cfg); got.Steps != best || !reproduces(got) {
		return r, errors.New("original mismatch did not reproduce")
	}
	if best > 1 && cfg.Spec != "" {
		runner, err := quint.Resolve()
		if err != nil {
			return r, err
		}
		if _, err := runner.Version(t.Context()); err != nil {
			return r, err
		}
		gen, err := runner.GenerateMBT(t.Context(), quint.GenerateOpts{
			Spec: cfg.Spec, Main: cfg.Module, Invariant: cfg.Invariant, OutDir: t.TempDir(),
			Traces: req.Budget, MaxSamples: req.Budget, MaxSteps: best - 1, Seed: "1",
		})
		if err != nil {
			return r, err
		}
		for _, path := range gen.TraceFiles {
			data, err := os.ReadFile(path)
			if err != nil {
				return r, err
			}
			candidate, err := itf.Parse(data)
			if err != nil {
				return r, err
			}
			r.Attempts++
			got := replayTrace(t, "candidate", "", r.Attempts, candidate, cfg)
			if got.Steps < best && reproduces(got) {
				best, raw, p.Seed = got.Steps, data, gen.Seed
				if best <= 1 {
					break
				}
			}
		}
		after, _, err := quint.SpecClosureSHA256(cfg.Spec)
		if err != nil || after != p.SpecSHA256 {
			return r, errors.New("model changed while shrinking")
		}
	}
	if best < r.Steps && (best > 0 || cfg.AllowZeroSteps) {
		r.ReducedSteps = best
		r.Reduced, err = conformance.AnnotateTrace(raw, p, best+1)
		if err != nil {
			return r, err
		}
		final, err := itf.Parse(r.Reduced)
		if err != nil {
			return r, err
		}
		if got := replayTrace(t, "reduced", "", 0, final, cfg); !reproduces(got) || got.Steps != best {
			return r, errors.New("reduced mismatch did not reproduce")
		}
	}
	return r, nil
}
