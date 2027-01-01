package quint

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/pkg/shared/home"
)

// GointVersion is the only release of goint whose output Vergo reads. goint
// promises to keep its exit codes and the words in brackets, and nothing else.
const GointVersion = "0.4.0"

// The engines that can check every run of a model up to a bound.
const (
	BackendGoint    = "goint"
	BackendApalache = "apalache"
)

// BoundedChecker checks every run of a model up to a bound. Goint does it by
// visiting each state, and Runner by asking Apalache.
type BoundedChecker interface {
	VerifyBMC(context.Context, BMCOpts) (*BMCResult, error)
	CheckBMCObservation(context.Context, BMCOpts, string) (*BMCObservationResult, error)
}

// Goint runs goint, which checks Quint models without Java.
type Goint struct{ Bin string }

// BundledGoint is where vergo setup installs goint.
func BundledGoint() (string, error) {
	root, err := home.Dir()
	if err != nil {
		return "", err
	}
	return filepath.Join(root, "goint-"+GointVersion), nil
}

// BundledGointRunner runs the goint in dir, which has the layout of BundledGoint.
func BundledGointRunner(dir string) *Goint { return &Goint{filepath.Join(dir, "goint")} }

// ResolveGoint finds goint through VERGO_GOINT_BIN, then where vergo setup
// installs it, then on PATH. Vergo's own copy comes before PATH because only one
// version works. The error is exec.ErrNotFound if it is in none of these.
func ResolveGoint() (*Goint, error) {
	if override := os.Getenv("VERGO_GOINT_BIN"); override != "" {
		bin, err := exec.LookPath(override)
		if err != nil {
			return nil, fmt.Errorf("VERGO_GOINT_BIN: %w", err)
		}
		return absGoint(bin)
	}
	if dir, err := BundledGoint(); err == nil {
		if _, err := os.Lstat(dir); err == nil {
			bin, err := exec.LookPath(BundledGointRunner(dir).Bin)
			if err != nil {
				return nil, fmt.Errorf("resolve goint: %w", err)
			}
			return absGoint(bin)
		}
	}
	bin, err := exec.LookPath("goint")
	if errors.Is(err, exec.ErrNotFound) {
		return nil, fmt.Errorf("goint not found. It checks every run of a model. Run vergo setup -quint to install it, or set VERGO_GOINT_BIN: %w", exec.ErrNotFound)
	}
	if err != nil {
		return nil, fmt.Errorf("resolve goint: %w", err)
	}
	return absGoint(bin)
}

func absGoint(bin string) (*Goint, error) {
	bin, err := filepath.Abs(bin)
	if err != nil {
		return nil, fmt.Errorf("resolve goint path: %w", err)
	}
	return &Goint{bin}, nil
}

// Version fails for any other version than GointVersion.
func (g *Goint) Version(ctx context.Context) (string, error) {
	stdout, stderr, err := runLimited(ctx, exec.CommandContext(ctx, g.Bin, "--version"), gointOutputLimit)
	if err != nil {
		return "", commandOutput{stdout: stdout, stderr: stderr}.diagnosticOf("goint", "read version", err)
	}
	name, version, _ := strings.Cut(strings.TrimSpace(stdout), " ")
	if name != "goint" || version != GointVersion {
		return "", fmt.Errorf("unsupported goint version %.100q. Vergo needs %s. Run vergo setup -quint to install it", strings.TrimSpace(stdout), GointVersion)
	}
	return version, nil
}

// VerifyBMC visits every state that the model reaches in at most opts.MaxSteps steps.
func (g *Goint) VerifyBMC(ctx context.Context, opts BMCOpts) (*BMCResult, error) {
	if opts.Invariant == "" || opts.MaxSteps <= 0 || opts.RequireSelectors && !validBMCSelectors(opts.Main, opts.Invariant) {
		return nil, errors.New("bounded safety requires an invariant and a positive bound, and with observations also a module")
	}
	out, err := g.verify(ctx, opts.Spec, "violation", append([]string{"--invariant=" + opts.Invariant}, opts.gointFlags()...)...)
	if err != nil {
		return nil, err
	}
	result := &BMCResult{Duration: out.duration, Stdout: out.stdout, Stderr: out.stderr}
	switch out.verdict {
	case "ok", "incomplete":
		if err := out.completeTo(opts.MaxSteps); err != nil {
			return nil, err
		}
		if !out.lists("Checked invariants", opts.Invariant) {
			return nil, out.unexpected("it does not name the invariant")
		}
		result.Status, result.Stuck = "checked_bounded", strings.Contains(out.stdout, "\n"+gointStuck+"\n")
	case "violation":
		if simpleSelector.MatchString(opts.Invariant) && out.subject != opts.Invariant {
			return nil, out.unexpected("it does not name the invariant")
		}
		result.Status = "refuted"
		result.Failure = &ModelFailure{Mode: "verify", Backend: BackendGoint, MaxSteps: opts.MaxSteps, ITF: out.itf, captureErr: out.captureErr}
	default:
		return nil, out.unexpected("this is no answer about an invariant")
	}
	return result, nil
}

// CheckBMCObservation finds a shortest run to a state in which one named
// observation is true. It checks no invariant, so a violation cannot count as a
// witness. Check safety separately.
func (g *Goint) CheckBMCObservation(ctx context.Context, opts BMCOpts, name string) (*BMCObservationResult, error) {
	if !validBMCSelectors(opts.Main, name) || opts.MaxSteps <= 0 {
		return nil, errors.New("bounded observation requires a module, observation identifier and positive safety bound")
	}
	out, err := g.verify(ctx, opts.Spec, "observed", append([]string{"--no-invariant", "--observation=" + name}, opts.gointFlags()...)...)
	if err != nil {
		return nil, err
	}
	result := &BMCObservationResult{Duration: out.duration}
	switch out.verdict {
	case "not observed":
		if out.subject != name {
			return nil, out.unexpected("it does not name the observation")
		}
		return result, nil
	case "incomplete":
		if err := out.completeTo(opts.MaxSteps); err != nil {
			return nil, err
		}
		if !out.lists("Observations not reached so far", name) {
			return nil, out.unexpected("it does not name the observation")
		}
		return result, nil
	case "observed":
		if out.subject != name {
			return nil, out.unexpected("it does not name the observation")
		}
	default:
		return nil, out.unexpected("this is no answer about an observation")
	}
	if out.captureErr != nil {
		return nil, fmt.Errorf("goint observation %q: read witness: %w", name, out.captureErr)
	}
	step, err := ValidateGointWitness(out.itf, opts.MaxSteps)
	if err != nil {
		return nil, fmt.Errorf("goint observation %q: %w", name, err)
	}
	if step != out.depth {
		return nil, out.unexpected("the witness has another length")
	}
	result.Reached, result.Step, result.ITF = true, step, out.itf
	return result, nil
}

func (opts BMCOpts) gointFlags() []string { return runFlags(opts.Main, "", 0, opts.MaxSteps, "") }

const (
	gointOutputLimit = 16 << 20
	gointStuck       = "[warning] The step is not possible in any state, so only the initial states were checked"
)

// Every line of a state that goint prints is indented, and it escapes line
// breaks in text, so a model cannot print a line that looks like a verdict.
var (
	gointVerdict = regexp.MustCompile(`(?m)^\[(ok|violation|observed|not observed|incomplete|failure)\] (.*)$`)
	gointStats   = regexp.MustCompile(`(?m)^.*\(([1-9][0-9]*) states?, up to ([0-9]+) steps?, [0-9.a-zµ]+\)$`)
	gointAfter   = regexp.MustCompile(`^(.+): (?:(?:true|false) after ([0-9]+) steps?|false for this behavior)$`)
	gointNone    = regexp.MustCompile(`^No reachable state satisfies (.+) \([0-9]+ states?, `)
)

// gointOutput is a finished search. Its verdict fits the exit code, and there
// is only one.
type gointOutput struct {
	commandOutput
	verdict, text string
	subject       string // The property that a violation or observation names.
	states, depth int
	itf           json.RawMessage
	captureErr    error
}

func (o *gointOutput) unexpected(why string) error {
	return o.diagnosticOf("goint", "verify", fmt.Errorf("unexpected output: %s", why))
}

// completeTo reports whether the search visited every state within steps. goint
// exits with the same code if it runs out of states or memory, and then it has
// not answered the question.
func (o *gointOutput) completeTo(steps int) error {
	if o.verdict == "ok" {
		return nil
	}
	rest, ok := strings.CutPrefix(o.text, "The search stopped at --max-steps="+strconv.Itoa(steps))
	if ok && o.depth == steps && (strings.HasPrefix(rest, ". No violation so far (") || strings.HasPrefix(rest, " (")) {
		return nil
	}
	reason, _, _ := strings.Cut(o.text, " (")
	return fmt.Errorf("goint did not finish: %s. It looked at %d states. Make the model smaller or the bound lower, or %s", reason, o.states, useApalache)
}

const useApalache = "use Apalache, which needs Java 21 and does not visit each state. Set bmc_backend: apalache in vergo.yaml, or pass -backend apalache to vergo model verify"

// lists reports whether goint says that it checked exactly this.
func (o *gointOutput) lists(label, property string) bool {
	squeeze := func(s string) string { return strings.Join(strings.Fields(s), "") }
	found := 0
	for line := range strings.SplitSeq(o.stdout, "\n") {
		if rest, ok := strings.CutPrefix(line, label+": "); ok {
			if squeeze(rest) != squeeze(property) {
				return false
			}
			found++
		}
	}
	return found == 1
}

// verify runs a search. witness is the status of the trace that it can write.
func (g *Goint) verify(ctx context.Context, spec, witness string, flags ...string) (*gointOutput, error) {
	spec, err := specPath(spec)
	if err != nil {
		return nil, err
	}
	tmp, err := os.MkdirTemp("", "vergo-goint-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	tmp, err = filepath.Abs(tmp)
	if err != nil {
		return nil, err
	}
	trace := filepath.Join(tmp, "trace.itf.json")
	// The trace names the model as it is given here, so leave out the directory.
	cmd := exec.CommandContext(ctx, g.Bin, append(append([]string{"verify"}, flags...), "--out-itf="+trace, "--", filepath.Base(spec))...)
	cmd.Dir = filepath.Dir(spec)
	start := time.Now()
	stdout, stderr, err := runLimited(ctx, cmd, gointOutputLimit)
	// The file is gone when someone reads this.
	stdout = strings.Replace(stdout, "The trace is in "+trace+"\n", "", 1)
	out := &gointOutput{commandOutput: commandOutput{stdout, stderr, time.Since(start)}}
	code := 0
	if err != nil {
		exit := new(exec.ExitError)
		if ctx.Err() != nil || !errors.As(err, &exit) || exit.ExitCode() < 1 {
			return nil, out.diagnosticOf("goint", "verify", err)
		}
		code = exit.ExitCode()
	}
	if code == 2 {
		return nil, out.mistake()
	}
	if err := out.parse(code); err != nil {
		return nil, err
	}
	info, err := os.Lstat(trace)
	switch {
	case out.verdict != witness:
		if !errors.Is(err, os.ErrNotExist) {
			return nil, out.unexpected("a trace without a reason")
		}
	case err != nil || !info.Mode().IsRegular() || info.Size() > MaxWitnessBytes:
		out.captureErr = errors.New("missing, invalid or oversized trace")
	default:
		out.itf, out.captureErr = os.ReadFile(trace)
	}
	return out, nil
}

// mistake explains exit code 2, for which goint has no answer.
func (o *gointOutput) mistake() error {
	text := strings.TrimSpace(strings.TrimSpace(o.stdout) + "\n" + strings.TrimSpace(o.stderr))
	if strings.Contains(text, "[QNT501]") || strings.Contains(text, "goint has nothing in place of") {
		text += "\n\ngoint visits each state, so it cannot choose from a set without an end. Choose from a finite set, or " + useApalache
	}
	return fmt.Errorf("goint could not check the model:\n%s", text)
}

func (o *gointOutput) parse(code int) error {
	o.stdout = strings.ReplaceAll(o.stdout, "\r\n", "\n")
	verdicts := gointVerdict.FindAllStringSubmatch(o.stdout, -1)
	stats := gointStats.FindAllStringSubmatch(o.stdout, -1)
	if len(verdicts) != 1 || len(stats) != 1 {
		return o.unexpected("expected one verdict with the number of states")
	}
	o.verdict, o.text = verdicts[0][1], verdicts[0][2]
	want, known := map[string]int{"ok": 0, "observed": 0, "violation": 1, "not observed": 1, "incomplete": 3}[o.verdict]
	if !known || want != code {
		return o.unexpected(fmt.Sprintf("the verdict does not fit exit code %d", code))
	}
	states, err1 := strconv.Atoi(stats[0][1])
	depth, err2 := strconv.Atoi(stats[0][2])
	if err1 != nil || err2 != nil {
		return o.unexpected("the number of states is too large")
	}
	o.states, o.depth = states, depth
	switch o.verdict {
	case "violation", "observed":
		m := gointAfter.FindStringSubmatch(o.text)
		if m == nil {
			return o.unexpected("the verdict names no property")
		}
		o.subject = m[1]
	case "not observed":
		if m := gointNone.FindStringSubmatch(o.text); m != nil {
			o.subject = m[1]
		}
	}
	return nil
}

// runLimited keeps reading to avoid blocking the child on a full pipe. A
// result that is cut off is an error.
func runLimited(ctx context.Context, cmd *exec.Cmd, limit int) (string, string, error) {
	if err := ctx.Err(); err != nil {
		return "", "", err
	}
	stdout, stderr := limitedBuffer{limit: limit}, limitedBuffer{limit: limit}
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	cmd.WaitDelay = 2 * time.Second
	err := cmd.Run()
	if ctx.Err() != nil {
		err = ctx.Err()
	} else if stdout.overflow || stderr.overflow {
		err = errors.New("output exceeded diagnostic limit")
	}
	return stdout.buf.String(), stderr.buf.String(), err
}

type limitedBuffer struct {
	buf      bytes.Buffer
	limit    int
	overflow bool
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	n := len(p)
	if left := b.limit - b.buf.Len(); n > left {
		p = p[:left]
		b.overflow = true
	}
	_, err := b.buf.Write(p)
	return n, err
}
