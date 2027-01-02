package quint

import (
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

// WriteFailure creates a private failure file beneath root. Do not follow
// symlinks at either directory, even if their destination is in the module.
func WriteFailure(root, prefix, suffix string, data []byte) (string, error) {
	name := prefix + "-" + rand.Text() + "." + suffix
	if filepath.Base(name) != name || !filepath.IsLocal(name) {
		return "", fmt.Errorf("invalid failure name %q", name)
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return "", err
	}
	defer dir.Close()
	for _, component := range []string{".vergo", "failures"} {
		if err := dir.Mkdir(component, 0700); err != nil && !errors.Is(err, os.ErrExist) {
			return "", err
		}
		info, err := dir.Lstat(component)
		if err != nil {
			return "", err
		}
		if !info.IsDir() {
			return "", fmt.Errorf("%s must be a directory", filepath.Join(dir.Name(), component))
		}
		dir, err = dir.OpenRoot(component)
		if err != nil {
			return "", err
		}
		defer dir.Close()
		if actual, err := dir.Stat("."); err != nil || !os.SameFile(info, actual) {
			return "", fmt.Errorf("%s changed while opening failure directory", component)
		}
	}
	f, err := dir.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return "", err
	}
	_, err = f.Write(data)
	if err = errors.Join(err, f.Close()); err != nil {
		return "", errors.Join(err, dir.Remove(name))
	}
	return filepath.Join(root, ".vergo", "failures", name), nil
}

// ModelFailure holds the model-only ITF from the same invocation that
// reported the violation. Never rerun a nondeterministic check to save it.
type ModelFailure struct {
	Mode       string          `json:"mode"`
	Backend    string          `json:"backend,omitempty"` // The engine of a bounded check.
	Seed       string          `json:"seed,omitempty"`
	Samples    int             `json:"samples,omitempty"`
	MaxSteps   int             `json:"max_steps"`
	ITF        json.RawMessage `json:"itf"`
	captureErr error
}

// Counterexample is the summary in a failed receipt. The full diagnostic
// contains a model trace, which need not include Go-driver action picks.
type Counterexample struct {
	Path  string          `json:"path"`
	Step  int             `json:"step"`
	State json.RawMessage `json:"state"`
	Rerun string          `json:"rerun"`
}

func (c *Counterexample) String() string {
	return fmt.Sprintf("counterexample at step %d saved to %s\nRerun: %s", c.Step, c.Path, c.Rerun)
}

func (f *ModelFailure) rerun(spec, module, invariant string) string {
	// Quote each free-form argument for a POSIX shell. This is for display
	// only. Vergo never executes commands embedded in a failure file.
	quote := func(arg string) string { return "'" + strings.ReplaceAll(arg, "'", "'\\''") + "'" }
	args := []string{"vergo", "model", f.Mode, "-spec", quote(spec), "-invariant", quote(invariant), "-max-steps", strconv.Itoa(f.MaxSteps)}
	if module != "" {
		args = append(args, "-module", quote(module))
	}
	if f.Backend == BackendApalache {
		args = append(args, "-backend", f.Backend)
	}
	if f.Mode == "sim" {
		args = append(args, "-samples", strconv.Itoa(f.Samples), "-seed", quote(f.Seed))
	}
	return strings.Join(args, " ")
}

// SaveCounterexample archives a refutation including its exact ITF state
// history and model configuration. A persistence error never clears a verdict.
func SaveCounterexample(root, spec, module, invariant, digest string, f *ModelFailure) (*Counterexample, error) {
	if f == nil {
		return nil, errors.New("missing Quint refutation")
	}
	if f.captureErr != nil {
		return nil, fmt.Errorf("read Quint counterexample: %w", f.captureErr)
	}
	if f.Mode == "sim" && strings.TrimSpace(f.Seed) == "" {
		return nil, errors.New("missing simulation seed")
	}
	var trace struct {
		Meta   struct{ Format, Status string } `json:"#meta"`
		States []json.RawMessage               `json:"states"`
	}
	if err := json.Unmarshal(f.ITF, &trace); err != nil {
		return nil, fmt.Errorf("invalid counterexample ITF: %w", err)
	}
	if trace.Meta.Format != "ITF" || (trace.Meta.Status != "" && trace.Meta.Status != "violation") || len(trace.States) == 0 || len(trace.States)-1 > f.MaxSteps {
		return nil, errors.New("inconsistent Quint counterexample ITF")
	}
	for i, state := range trace.States {
		if len(state) == 0 || state[0] != '{' {
			return nil, fmt.Errorf("invalid ITF state at step %d", i)
		}
	}
	step := len(trace.States) - 1
	c := &Counterexample{Step: step, State: trace.States[step], Rerun: f.rerun(spec, module, invariant)}
	engine := GointVersion
	if f.Backend == BackendApalache {
		engine = ""
	}
	entry := struct {
		Version      int    `json:"version"`
		Kind         string `json:"kind"`
		Spec         string `json:"spec"`
		SpecSHA256   string `json:"spec_sha256"`
		GointVersion string `json:"goint_version,omitempty"`
		Module       string `json:"module"`
		Invariant    string `json:"invariant"`
		Rerun        string `json:"rerun"`
		*ModelFailure
	}{1, "quint_model", spec, digest, engine, module, invariant, c.Rerun, f}
	data, err := json.MarshalIndent(entry, "", "  ")
	if err != nil {
		return nil, err
	}
	path, err := WriteFailure(root, "model", "json", append(data, '\n'))
	if err != nil {
		return nil, err
	}
	c.Path = path
	return c, nil
}
