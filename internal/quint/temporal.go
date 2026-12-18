package quint

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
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

// TemporalResult is diagnostic only. LoopTo indexes a TLC state starting at 1.
// A stuttering tail loops back to the last concrete state.
type TemporalResult struct {
	TemporalOpts
	Status          string `json:"status"`
	DistinctStates  int    `json:"distinct_states,omitempty"`
	LoopTo          int    `json:"loop_to,omitempty"`
	Witness         string `json:"witness,omitempty"`
	QuintVersion    string `json:"quint_version,omitempty"`
	ApalacheVersion string `json:"apalache_version,omitempty"`
	TLCVersion      string `json:"tlc_version,omitempty"`
	SpecSHA256      string `json:"spec_sha256,omitempty"`
	Output          string `json:"output,omitempty"`
}

var temporalName = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z_0-9]*$`)

// VerifyTemporal runs the experimental Quint 0.35 TLC backend. --out suppresses
// TLC's graph statistics and loop witness, so require the verbose protocol.
// No verification receipt or claim tier is produced.
func (r *Runner) VerifyTemporal(ctx context.Context, opts TemporalOpts) (TemporalResult, error) {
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
		if !temporalName.MatchString(name) {
			return res, fmt.Errorf("TLC expects simple module, action and temporal identifiers, got %q", name)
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
	res.SpecSHA256, _, err = SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	tmp, err := os.MkdirTemp("", "vergo-tlc-")
	if err != nil {
		return res, err
	}
	defer os.RemoveAll(tmp)
	dir, err := filepath.Abs(tmp)
	if err != nil {
		return res, err
	}
	cmd, err := r.command(ctx, dir, "verify", "--backend=tlc", "--verbosity=3", "--main="+opts.Main, "--init="+opts.Init, "--step="+opts.Step, "--temporal="+opts.Temporal, spec)
	if err != nil {
		return res, err
	}
	cancelTLCGroup(cmd)
	cmd.WaitDelay = 2 * time.Second
	var stdout, stderr tlcBuffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	runErr := cmd.Run()
	res.Output = stdout.buf.String()
	if stderr.buf.Len() != 0 {
		res.Output += "\n--- stderr ---\n" + stderr.buf.String()
	}
	if err := ctx.Err(); err != nil {
		return res, err
	}
	if stdout.overflow || stderr.overflow {
		return res, errors.New("TLC output exceeded diagnostic limit")
	}
	code := 0
	if runErr != nil {
		var exit *exec.ExitError
		if !errors.As(runErr, &exit) || exit.ExitCode() != 1 {
			return res, fmt.Errorf("run TLC: %w", runErr)
		}
		code = 1
	}
	after, _, err := SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	if after != res.SpecSHA256 {
		return res, errors.New("Quint model changed while checking temporal property")
	}
	if err := res.readTLC(stdout.buf.String(), stderr.buf.String(), code); err != nil {
		return res, err
	}
	return res, nil
}

// Keep reading to avoid blocking the child on a full pipe. Never classify a
// prefix as a completed run.
type tlcBuffer struct {
	buf      bytes.Buffer
	overflow bool
}

func (b *tlcBuffer) Write(p []byte) (int, error) {
	const limit = 2 << 20
	n := len(p)
	if n > limit-b.buf.Len() {
		p = p[:limit-b.buf.Len()]
		b.overflow = true
	}
	_, err := b.buf.Write(p)
	return n, err
}

var (
	translatorBanner = regexp.MustCompile(`(?m)^# APALACHE version: (\S+) `)
	tlcBanner        = regexp.MustCompile(`(?m)^TLC2 Version (\S+)$`)
	completeCheck    = regexp.MustCompile(`(?m)^Checking temporal properties for the complete state space with ([1-9][0-9]*) total distinct states at .+$`)
	graphStats       = regexp.MustCompile(`(?m)^([1-9][0-9]*) states generated, ([1-9][0-9]*) distinct states found, 0 states left on queue\.$`)
	tlcSuccess       = regexp.MustCompile(`^\[ok\] No violation found \([0-9]+ms\)\.$`)
	tlcViolation     = regexp.MustCompile(`^\[violation\] Found an issue \([0-9]+ms\)\.$`)
	badDiagnostic    = regexp.MustCompile(`(?i)^(error\b|fatal\b|exception\b|\[failure\]|\[error\])|exception in thread|outofmemoryerror|unsupported|not supported|timed out|do you want to proceed|\(y/n\)`)
)

const (
	violated         = "Error: Temporal property q_temporalProps was violated."
	behavior         = "Error: The following behavior constitutes a counter-example:"
	finishedTemporal = "Finished checking temporal properties in "
	completed        = "Model checking completed. No error has been found."
)

// Quint combines temporal selectors into q_temporalProps. Passing exactly one
// identifier above makes a violation unambiguous. Reject success on a partial
// search, even when the wrapper exits zero.
func (r *TemporalResult) readTLC(stdout, stderr string, exit int) error {
	stdout = strings.TrimSpace(strings.ReplaceAll(stdout, "\r\n", "\n"))
	// TLC emits its verdict and phase markers only on stdout. stderr may
	// include launcher warnings and Quint's generic counterexample message.
	for _, marker := range []string{"[ok]", "[violation]", "[TLC]", "TLC2 Version ", "Checking temporal properties for ", finishedTemporal, completed, "states left on queue."} {
		if strings.Contains(stderr, marker) {
			return errors.New("unexpected TLC status on stderr")
		}
	}
	for line := range strings.SplitSeq(stdout+"\n"+stderr, "\n") {
		line = strings.TrimSpace(line)
		if exit == 1 && (line == violated || line == behavior || line == "error: found a counterexample") {
			continue
		}
		if badDiagnostic.MatchString(line) {
			return fmt.Errorf("TLC did not complete: %.300s", line)
		}
	}
	if banner := translatorBanner.FindStringSubmatch(stdout); banner != nil {
		r.ApalacheVersion = banner[1]
	}
	banner := tlcBanner.FindAllStringSubmatch(stdout, -1)
	checks := completeCheck.FindAllStringSubmatch(stdout, -1)
	stats := graphStats.FindAllStringSubmatch(stdout, -1)
	if len(banner) != 1 || len(checks) != 1 || len(stats) != 1 || stats[0][2] != checks[0][1] {
		return errors.New("missing or inconsistent TLC temporal search statistics")
	}
	generated, err := strconv.Atoi(stats[0][1])
	distinct, parseErr := strconv.Atoi(stats[0][2])
	if err != nil || parseErr != nil || generated < distinct {
		return errors.New("invalid TLC state counts")
	}
	r.TLCVersion = banner[0][1]
	// Require each phase once, in order. The completion marker must follow
	// temporal analysis and precede the final graph summary.
	phases := []string{"[TLC] Running TLC model checker...", banner[0][0], "Semantic processing of module " + r.Main + "\n", checks[0][0]}
	if exit == 1 {
		phases = append(phases, violated, behavior)
	}
	phases = append(phases, finishedTemporal)
	if exit == 0 {
		phases = append(phases, completed)
	}
	phases = append(phases, "\n"+stats[0][0], "The depth of the complete state graph search is ", "\nFinished in ")
	rest := stdout
	for _, phase := range phases {
		if strings.Count(stdout, phase) != 1 || !strings.Contains(rest, phase) {
			return fmt.Errorf("missing or ambiguous TLC phase %q", phase)
		}
		_, rest, _ = strings.Cut(rest, phase)
	}
	last := stdout[strings.LastIndex(stdout, "\n")+1:]
	switch {
	case exit == 0 && tlcSuccess.MatchString(last) && strings.Count(stdout, "[ok]") == 1 && !strings.Contains(stdout, "[violation]"):
		r.Status = "no_violation"
	case exit == 1 && tlcViolation.MatchString(last) && strings.Count(stdout, "[violation]") == 1 && !strings.Contains(stdout, "[ok]") && !strings.Contains(stdout, completed):
		_, tail, _ := strings.Cut(stdout, behavior)
		witness, _, _ := strings.Cut(tail, finishedTemporal)
		loop, err := witnessLoop(strings.TrimSpace(witness))
		if err != nil {
			return err
		}
		r.LoopTo = loop
		r.Witness = strings.TrimSpace(witness)
		r.Status = "refuted"
	default:
		return errors.New("TLC verdict missing or inconsistent with process exit")
	}
	r.DistinctStates = distinct
	return nil
}

var stateHeader = regexp.MustCompile(`^State ([1-9][0-9]*): (<.+>|Stuttering)$`)
var backEdge = regexp.MustCompile(`^Back to state ([1-9][0-9]*): <.+>$`)

// Retain the textual assignments verbatim. TLC does not emit an MBT trace.
func witnessLoop(witness string) (int, error) {
	blocks := strings.Split(witness, "\n\n")
	if len(blocks) < 2 {
		return 0, errors.New("TLC violation without a loop witness")
	}
	for i, block := range blocks[:len(blocks)-1] {
		line, body, _ := strings.Cut(block, "\n")
		match := stateHeader.FindStringSubmatch(line)
		if match == nil || match[1] != strconv.Itoa(i+1) || match[2] == "Stuttering" || (i == 0 && match[2] != "<Initial predicate>") || !strings.Contains(body, " = ") {
			return 0, fmt.Errorf("malformed TLC witness state %d", i+1)
		}
	}
	tail := blocks[len(blocks)-1]
	if tail == fmt.Sprintf("State %d: Stuttering", len(blocks)) {
		return len(blocks) - 1, nil
	}
	if edge := backEdge.FindStringSubmatch(tail); edge != nil {
		if n, err := strconv.Atoi(edge[1]); err == nil && n < len(blocks) {
			return n, nil
		}
	}
	return 0, errors.New("missing or invalid TLC loop target")
}
