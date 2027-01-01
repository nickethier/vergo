package quint

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"time"
)

// TemporalOpts selects one named temporal formula in a trusted finite model.
// Fairness assumptions belong to the formula itself.
type TemporalOpts struct {
	Spec     string `json:"spec"`
	Main     string `json:"main"`
	Init     string `json:"init"`
	Step     string `json:"step"`
	Temporal string `json:"temporal"`
}

// TemporalResult is diagnostic only. LoopTo is the state that a violation goes
// back to, counting the initial state as zero, as Witness does. It is nil
// without a violation. A violation that stays in a state for ever loops back to
// the last one.
type TemporalResult struct {
	TemporalOpts
	Status         string `json:"status"`
	Formula        string `json:"formula,omitempty"`
	DistinctStates int    `json:"distinct_states,omitempty"`
	LoopTo         *int   `json:"loop_to,omitempty"`
	Witness        string `json:"witness,omitempty"`
	// Warnings say why a property that holds may say little.
	Warnings     []string `json:"warnings,omitempty"`
	QuintVersion string   `json:"quint_version,omitempty"`
	GointVersion string   `json:"goint_version,omitempty"`
	SpecSHA256   string   `json:"spec_sha256,omitempty"`
	Output       string   `json:"output,omitempty"`
}

var simpleSelector = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z_0-9]*$`)

// VerifyTemporal checks a temporal property with goint, in every state of the
// model. The Quint in r shows which formula the name stands for. No verification
// receipt or claim tier is produced.
func (g *Goint) VerifyTemporal(ctx context.Context, r *Runner, opts TemporalOpts) (TemporalResult, error) {
	if opts.Main == "" {
		opts.Main = strings.TrimSuffix(filepath.Base(opts.Spec), ".qnt")
	}
	if opts.Init == "" {
		opts.Init = "init"
	}
	if opts.Step == "" {
		opts.Step = "step"
	}
	res := TemporalResult{TemporalOpts: opts, Status: "incomplete"}
	spec, err := specPath(opts.Spec)
	if err != nil {
		return res, err
	}
	for _, name := range []string{opts.Main, opts.Init, opts.Step, opts.Temporal} {
		if !simpleSelector.MatchString(name) {
			return res, fmt.Errorf("expected simple module, action and temporal identifiers, got %q", name)
		}
	}
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
	}
	res.QuintVersion, err = r.Version(ctx)
	if err != nil {
		return res, err
	}
	res.GointVersion, err = g.Version(ctx)
	if err != nil {
		return res, err
	}
	res.SpecSHA256, _, err = SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	selectors := []string{"--main=" + opts.Main, "--init=" + opts.Init, "--step=" + opts.Step, "--temporal=" + opts.Temporal}
	compiled, diagnostics, err := r.compileTemporal(ctx, append(selectors, spec)...)
	if err == nil {
		err = checkTemporalDiagnostics(diagnostics)
	}
	if err == nil {
		res.Formula, err = opts.compiledFormula(compiled)
	}
	if err != nil {
		res.Output = compiled + "\n" + diagnostics
		return res, fmt.Errorf("compile temporal selectors: %w", err)
	}
	out, err := g.verify(ctx, spec, "violation", append(selectors, "--no-invariant")...)
	if err != nil {
		return res, err
	}
	res.Output = out.stdout
	if out.stderr != "" {
		res.Output += "\n--- stderr ---\n" + out.stderr
	}
	after, _, err := SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	if after != res.SpecSHA256 {
		return res, errors.New("Quint model changed while checking temporal property")
	}
	return res, res.read(out)
}

// read takes only an answer about every state. A search that stopped at a limit
// has none.
func (r *TemporalResult) read(out *gointOutput) error {
	switch out.verdict {
	case "ok":
		if !out.lists("Checked temporal properties", r.Temporal) {
			return out.unexpected("it does not name the temporal property")
		}
		for line := range strings.SplitSeq(out.stdout, "\n") {
			if text, ok := strings.CutPrefix(line, "[warning] "); ok {
				r.Warnings = append(r.Warnings, text)
			}
		}
		r.Status = "no_violation"
	case "violation":
		if out.subject != r.Temporal {
			return out.unexpected("it does not name the temporal property")
		}
		if out.captureErr != nil {
			return fmt.Errorf("read temporal witness: %w", out.captureErr)
		}
		var trace struct {
			Loop   *int              `json:"loop"`
			States []json.RawMessage `json:"states"`
		}
		if err := json.Unmarshal(out.itf, &trace); err != nil {
			return fmt.Errorf("read temporal witness: %w", err)
		}
		// Without a loop it would be a violation of something else.
		if trace.Loop == nil || *trace.Loop < 0 || *trace.Loop >= len(trace.States) {
			return errors.New("temporal violation without a loop witness")
		}
		witness, _, _ := strings.Cut(out.stdout, "\n[violation] ")
		r.LoopTo, r.Witness, r.Status = trace.Loop, strings.TrimSpace(witness), "refuted"
	default:
		return fmt.Errorf("the temporal check did not finish: %s", out.text)
	}
	r.DistinctStates = out.states
	return nil
}

// compileTemporal returns the model that Quint's frontend makes of a file.
func (r *Runner) compileTemporal(ctx context.Context, args ...string) (string, string, error) {
	cmd, err := r.command(ctx, "", append([]string{"compile", "--target=json"}, args...)...)
	if err != nil {
		return "", "", err
	}
	// Quint 0.35 can exit successfully before Node drains a large JSON
	// write to a pipe. A regular file gives Node synchronous stdout writes.
	ir, err := os.CreateTemp("", "vergo-selectors-*.json")
	if err != nil {
		return "", "", err
	}
	defer os.Remove(ir.Name())
	defer ir.Close()
	stderr := limitedBuffer{limit: temporalOutputLimit}
	cmd.Stdout, cmd.Stderr, cmd.WaitDelay = ir, &stderr, 2*time.Second
	err = cmd.Run()
	// One extra byte detects overflow even after a complete JSON value.
	data, readErr := io.ReadAll(io.NewSectionReader(ir, 0, temporalOutputLimit+1))
	switch {
	case ctx.Err() != nil:
		err = ctx.Err()
	case err == nil && readErr != nil:
		err = fmt.Errorf("read temporal compilation: %w", readErr)
	case err == nil && (len(data) > temporalOutputLimit || stderr.overflow):
		err = errors.New("temporal output exceeded diagnostic limit")
	}
	return string(data), stderr.buf.String(), err
}

const temporalOutputLimit = 2 << 20

var badDiagnostic = regexp.MustCompile(`(?i)^(error\b|fatal\b|exception\b|\[failure\]|\[error\])|exception in thread|outofmemoryerror|unsupported|not supported|timed out|do you want to proceed|\(y/n\)`)

// checkTemporalDiagnostics refuses a compilation that went wrong although
// Quint exited successfully.
func checkTemporalDiagnostics(output string) error {
	for line := range strings.SplitSeq(output, "\n") {
		if line = strings.TrimSpace(line); badDiagnostic.MatchString(line) {
			return fmt.Errorf("compilation did not complete: %.300s", line)
		}
	}
	return nil
}
