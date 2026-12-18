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
func replayMBT(root, target, test, recordedTest string, data []byte, budget int) (any, string, error) {
	if target == "" {
		return nil, "", errors.New("Quint ITF replay requires -target ID for a go-conformance target (see vergo plan)")
	}
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", err
	}
	idx := slices.IndexFunc(file.Targets, func(t manifest.Target) bool { return t.Name == target && t.Engine == engineConformance })
	if idx < 0 {
		return nil, "", fmt.Errorf("%q is not a go-conformance target", target)
	}
	cfg := file.Targets[idx]
	if test == "" {
		test = recordedTest
	}
	if test == "" && len(cfg.Tests) == 1 {
		test = cfg.Tests[0]
	}
	if !slices.Contains(cfg.Tests, test) {
		return nil, "", fmt.Errorf("select -test NAME from %v for %s", cfg.Tests, target)
	}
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
	dir, err := os.MkdirTemp("", "vergo-mbt-replay-")
	if err != nil {
		return nil, "", err
	}
	defer os.RemoveAll(dir)
	dir, err = filepath.Abs(dir)
	if err != nil {
		return nil, "", err
	}
	request, err := json.Marshal(conformance.ReplayRequest{Test: test, Trace: data, Budget: budget})
	if err != nil {
		return nil, "", err
	}
	if err := os.WriteFile(filepath.Join(dir, "request.json"), request, 0600); err != nil {
		return nil, "", err
	}
	args := []string{"test", "-count=1", "-run", "^" + regexp.QuoteMeta(test) + "$"}
	if cfg.RaceEnabled() {
		args = append(args, "-race")
	}
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, "go", append(args, cfg.Package)...)
	cmd.Dir = root
	cmd.WaitDelay = 5 * time.Second
	cmd.Env = slices.DeleteFunc(os.Environ(), func(v string) bool {
		return strings.HasPrefix(v, conformance.ReplayEnv+"=") || strings.HasPrefix(v, conformance.EnvArtifactDir+"=")
	})
	cmd.Env = append(cmd.Env, conformance.ReplayEnv+"="+dir)
	out, err := cmd.CombinedOutput()
	if err != nil {
		return nil, "", fmt.Errorf("MBT replay failed (%w): %s", err, clip(string(out), 4000))
	}
	raw, err := os.ReadFile(filepath.Join(dir, "result.json"))
	if err != nil {
		return nil, "", fmt.Errorf("%s did not produce an MBT replay result. Select a test that calls mbt.Run directly", test)
	}
	var r conformance.ReplayResult
	if err := json.Unmarshal(raw, &r); err != nil {
		return nil, "", err
	}
	if r.Test != test || r.Steps != len(tr.States)-1 || r.Executed < 0 || r.Executed > r.Steps || r.Attempts < 0 || r.Attempts > budget || r.Artifact != "" {
		return nil, "", errors.New("inconsistent MBT replay result")
	}
	r.Target = target
	human := fmt.Sprintf("%s %s: %s (%d/%d steps, diagnostic replay only)", target, test, r.Status, r.Executed, r.Steps)
	if r.Status == "passed" && budget == 0 && r.Executed == r.Steps && len(r.Reduced) == 0 && r.Diagnosis == "" {
		return r, human, nil
	}
	if r.Status != "diverged" || r.Diagnosis == "" {
		return nil, "", errors.New("invalid MBT replay verdict")
	}
	human += "\n" + r.Diagnosis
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
		human += fmt.Sprintf("\nReduced %d to %d steps. Replay with vergo replay -target %s %s", r.Steps, r.ReducedSteps, target, r.Artifact)
	} else if budget > 0 {
		human += " No shorter reproducer found."
	}
	return r, human, errDivergence
}
