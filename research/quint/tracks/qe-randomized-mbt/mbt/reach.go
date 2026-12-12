package mbt

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
)

// Reachability is the machine-readable outcome of `quint run --observation X --out F`.
// It is derived from the exit code (1 = not observed) and the `status` field of the
// --out JSON ("observed" | "not observed"); no console text is parsed.
type Reachability struct {
	Observation string
	Observed    bool
	Status      string
	ExitCode    int
}

// Reach checks one observation definition (anti-vacuity / reachability goal).
// Quint stops at the first of several --observation flags, so each goal needs its own run.
func Reach(spec, main, observation string, seed, maxSamples, maxSteps int, dir string) (Reachability, error) {
	out := filepath.Join(dir, "reach_"+observation+".json")
	cmd := exec.Command("quint", "run", spec, "--main="+main, "--backend=rust",
		"--seed="+strconv.Itoa(seed), "--max-samples="+strconv.Itoa(maxSamples),
		"--max-steps="+strconv.Itoa(maxSteps), "--observation="+observation, "--out="+out)
	r := Reachability{Observation: observation}
	if err := cmd.Run(); err != nil {
		var ee *exec.ExitError
		if !errors.As(err, &ee) {
			return r, err
		}
		r.ExitCode = ee.ExitCode()
	}
	raw, err := os.ReadFile(out)
	if err != nil {
		return r, fmt.Errorf("quint wrote no --out JSON (exit %d): %w", r.ExitCode, err)
	}
	var doc struct {
		Status string `json:"status"`
	}
	if err := json.Unmarshal(raw, &doc); err != nil {
		return r, err
	}
	r.Status = doc.Status
	switch {
	case doc.Status == "observed" && r.ExitCode == 0:
		r.Observed = true
	case doc.Status == "not observed" && r.ExitCode == 1:
	default:
		return r, fmt.Errorf("unexpected observation outcome status=%q exit=%d", doc.Status, r.ExitCode)
	}
	return r, nil
}

// WitnessesProbe runs the deprecated --witnesses flag and returns its raw console
// output and exit code, to document its deprecation and fail-open behavior.
func WitnessesProbe(spec, main string, seed, maxSamples, maxSteps int, exprs ...string) (string, int, error) {
	args := []string{"run", spec, "--main=" + main, "--backend=rust", "--seed=" + strconv.Itoa(seed),
		"--max-samples=" + strconv.Itoa(maxSamples), "--max-steps=" + strconv.Itoa(maxSteps), "--verbosity=1", "--witnesses"}
	args = append(args, exprs...)
	out, err := exec.Command("quint", args...).CombinedOutput()
	code := 0
	var ee *exec.ExitError
	if errors.As(err, &ee) {
		code, err = ee.ExitCode(), nil
	}
	return strings.TrimSpace(string(out)), code, err
}
