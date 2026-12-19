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
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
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
		human += "\nReplay with " + r.ReplayCommand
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
		r.Campaign != nil || r.Timeline != nil || r.ReplayCommand != "" {
		return nil, "", errors.New("inconsistent MBT replay result")
	}
	human := fmt.Sprintf("%s %s: %s (%d/%d steps, diagnostic replay only)", target, test, r.Status, r.Executed, r.Steps)
	if r.Status == "passed" && budget == 0 && r.Executed == r.Steps && len(r.Reduced) == 0 && r.Diagnosis == "" {
		return r, human, nil
	}
	if r.Status != "diverged" || r.Diagnosis == "" {
		return nil, "", errors.New("invalid MBT replay verdict")
	}
	r.Timeline = conformance.MismatchTimeline(tr, r.Executed)
	text := conformance.FormatTimeline(r.Timeline)
	human += "\n" + r.Diagnosis + "\n" + text
	if budget > 0 {
		human += fmt.Sprintf("\nTried %d generated candidates.", r.Attempts)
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
		human += fmt.Sprintf("\nReduced %d to %d steps.", r.Steps, r.ReducedSteps)
	} else if budget > 0 {
		human += " No shorter reproducer found."
	}
	return r, human, errDivergence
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
	args := []string{"test", "-count=1", "-run", "^" + regexp.QuoteMeta(req.Test) + "$"}
	if cfg.RaceEnabled() {
		args = append(args, "-race")
	}
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, "go", append(args, cfg.Package)...)
	cmd.Dir = root
	cmd.WaitDelay = 5 * time.Second
	cmd.Env = slices.DeleteFunc(os.Environ(), func(v string) bool {
		return (req.Campaign && strings.HasPrefix(v, "VERGO_REQUIRE_QUINT=")) || strings.HasPrefix(v, conformance.EnvTarget+"=") || strings.HasPrefix(v, conformance.ReplayEnv+"=") || strings.HasPrefix(v, conformance.EnvArtifactDir+"=")
	})
	cmd.Env = append(cmd.Env, conformance.EnvTarget+"="+cfg.Name, conformance.ReplayEnv+"="+dir)
	operation := "replay"
	if req.Campaign {
		operation = "inspection"
		if cfg.QuintRequired() {
			cmd.Env = append(cmd.Env, "VERGO_REQUIRE_QUINT=1")
		}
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
