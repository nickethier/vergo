package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

// Only a trusted manifest selects code to execute. The file can identify a
// test within the selected target, never a package, environment or command.
func replayMBT(root, target, test, recordedTest, path string, data []byte, budget int) (any, string, error) {
	cfg, test, err := selectMBT(root, target, test, recordedTest)
	if err != nil {
		return nil, "", err
	}
	return replaySelected(root, cfg, test, path, data, budget)
}

func replaySelected(root string, cfg manifest.Target, test, path string, data []byte, budget int) (any, string, error) {
	result, human, err := diagnoseMBT(root, cfg, test, data, budget)
	if !errors.Is(err, errDivergence) {
		return result, human, err
	}
	r := result.(conformance.ReplayResult)
	if r.Artifact != "" {
		path = r.Artifact
	}
	r.ReplayCommand = replayCommand(cfg.Name, test, path)
	if r.ReplayCommand != "" {
		human += "\nRun these steps again: " + r.ReplayCommand
		if r.RegressionsDir != "" && r.Artifact != "" {
			human += keepHint(r.ReplayCommand, filepath.ToSlash(path))
		}
	}
	return r, human, err
}

func diagnoseMBT(root string, cfg manifest.Target, test string, data []byte, budget int) (any, string, error) {
	target := cfg.Name
	tr, err := itf.Parse(data)
	if err != nil {
		return nil, "", err
	}
	if len(tr.States) == 0 {
		return nil, "", errors.New("empty ITF history")
	}
	for i, s := range tr.States {
		if i > 0 && s.Action == "" {
			return nil, "", fmt.Errorf("state %d lacks mbt::actionTaken, generate with quint run --mbt", i)
		}
	}
	r, err := runMBTDriver(root, cfg, conformance.ReplayRequest{Test: test, Trace: data, Budget: budget})
	if err != nil {
		return nil, "", err
	}
	binding, err := conformance.CheckBinding(tr, r)
	if err != nil {
		return nil, "", err
	}
	if r.Annotated != (binding != nil) || r.Steps != len(tr.States)-1 || r.Executed < 0 || r.Executed > r.Steps || r.Attempts < 0 || r.Attempts > budget || r.Artifact != "" ||
		r.Campaign != nil || r.ReplayCommand != "" {
		return nil, "", errors.New("inconsistent MBT replay result")
	}
	if r.Status == "passed" && budget == 0 && r.Executed == r.Steps && len(r.Reduced) == 0 && r.Diagnosis == "" && r.Failure == nil {
		return r, fmt.Sprintf("%s %s: the code matched the model in all %s of this file. This run is not recorded, so vergo verify still has to check the target.", target, test, plural(r.Steps, "step")), nil
	}
	if r.Status != "diverged" && r.Status != "driver_error" || r.Diagnosis == "" || r.Failure == nil || len(r.Timeline) == 0 {
		return nil, "", errors.New("invalid MBT replay verdict")
	}
	human := fmt.Sprintf("%s %s: %s\n\n", target, test, r.Failure.Headline())
	failure, shown := r.Failure, r.Timeline
	summary := ""
	if budget > 0 {
		summary = fmt.Sprintf("\n\nTried %s.", plural(r.Attempts, "other sequence"))
	}
	if len(r.Reduced) > 0 {
		reduced, err := itf.Parse(r.Reduced)
		if budget == 0 || err != nil || len(reduced.States) == 0 || len(reduced.States)-1 != r.ReducedSteps || r.ReducedSteps >= r.Steps {
			return nil, "", errors.New("invalid MBT reduction")
		}
		path, err := quint.WriteFailure(root, "shrunk", "itf.json", r.Reduced)
		if err != nil {
			return nil, "", err
		}
		r.Artifact, err = filepath.Rel(root, path)
		if err != nil {
			return nil, "", err
		}
		r.Reduced = nil
		// Older test libraries only find runs that fail with the same values.
		shown = conformance.MismatchTimeline(reduced, r.ReducedSteps)
		if r.ReducedFailure != nil {
			failure, shown = r.ReducedFailure, r.ReducedTimeline
		}
		summary += fmt.Sprintf(" Shortened %d steps to these %d.", r.Steps, r.ReducedSteps)
	} else if budget > 0 {
		summary += " None that fails in the same way is shorter."
	}
	if r.Note != "" {
		summary += "\n" + r.Note
	}
	return r, human + failure.Text(shown) + summary, errDivergence
}

func selectMBT(root, target, test, recordedTest string) (manifest.Target, string, error) {
	if target == "" {
		return manifest.Target{}, "", errors.New("Quint ITF replay requires -target ID for a go-conformance target (see vergo plan)")
	}
	file, err := manifest.Load(root)
	if err != nil {
		return manifest.Target{}, "", err
	}
	return selectMBTTest(file, target, test, recordedTest)
}

func selectMBTTest(file *manifest.File, target, test, recordedTest string) (manifest.Target, string, error) {
	idx := slices.IndexFunc(file.Targets, func(t manifest.Target) bool { return t.Name == target && t.Engine == engineConformance })
	if idx < 0 {
		return manifest.Target{}, "", fmt.Errorf("%q is not a go-conformance target", target)
	}
	cfg := file.Targets[idx]
	if test == "" {
		test = recordedTest
	}
	if test == "" && len(cfg.Tests) == 1 {
		test = cfg.Tests[0]
	}
	if !slices.Contains(cfg.Tests, test) {
		return manifest.Target{}, "", fmt.Errorf("select -test NAME from %v for %s", cfg.Tests, target)
	}
	return cfg, test, nil
}

func runMBTDriver(root string, cfg manifest.Target, req conformance.ReplayRequest) (conformance.ReplayResult, error) {
	req.Target = cfg.Name
	dir, err := os.MkdirTemp("", "vergo-mbt-replay-")
	if err != nil {
		return conformance.ReplayResult{}, err
	}
	defer os.RemoveAll(dir)
	dir, err = filepath.Abs(dir)
	if err != nil {
		return conformance.ReplayResult{}, err
	}
	request, err := json.Marshal(req)
	if err != nil {
		return conformance.ReplayResult{}, err
	}
	if err := os.WriteFile(filepath.Join(dir, "request.json"), request, 0600); err != nil {
		return conformance.ReplayResult{}, err
	}
	args := []string{"test", "-count=1", "-run", exactTest(req.Test)}
	if cfg.RaceEnabled() {
		args = append(args, "-race")
	}
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, "go", append(args, cfg.Package)...)
	cmd.Dir = root
	cmd.WaitDelay = 5 * time.Second
	cmd.Env = mbtEnv(cfg, dir, req.Campaign)
	operation := "replay"
	if req.Campaign {
		operation = "inspection"
	}
	out, err := cmd.CombinedOutput()
	if err != nil {
		return conformance.ReplayResult{}, fmt.Errorf("MBT %s failed (%w): %s", operation, err, clip(string(out), 4000))
	}
	raw, err := os.ReadFile(filepath.Join(dir, "result.json"))
	if err != nil {
		return conformance.ReplayResult{}, fmt.Errorf("%s did not produce an MBT %s result. Select a non-skipped test that calls mbt.Run directly", req.Test, operation)
	}
	var r conformance.ReplayResult
	if req.Campaign {
		if err := conformance.DecodeGenerated(raw, &r); err != nil {
			return conformance.ReplayResult{}, fmt.Errorf("invalid MBT inspection response: %w", err)
		}
	} else if err := json.Unmarshal(raw, &r); err != nil {
		return conformance.ReplayResult{}, err
	}
	if r.Test != req.Test || r.Target != cfg.Name {
		return conformance.ReplayResult{}, errors.New("unexpected MBT test or target, check the Vergo test library version")
	}
	return r, nil
}

func exactTest(name string) string { return "^" + regexp.QuoteMeta(name) + "$" }

// mbtEnv is the environment of a test that answers the request in dir. The
// target decides whether a campaign requires Quint.
func mbtEnv(cfg manifest.Target, dir string, campaign bool) []string {
	env := slices.DeleteFunc(os.Environ(), func(v string) bool {
		return (campaign && strings.HasPrefix(v, "VERGO_REQUIRE_QUINT=")) || strings.HasPrefix(v, conformance.EnvTarget+"=") || strings.HasPrefix(v, conformance.ReplayEnv+"=") || strings.HasPrefix(v, conformance.EnvArtifactDir+"=")
	})
	env = append(env, conformance.EnvTarget+"="+cfg.Name, conformance.ReplayEnv+"="+dir)
	if campaign && cfg.QuintRequired() {
		env = append(env, "VERGO_REQUIRE_QUINT=1")
	}
	return env
}
