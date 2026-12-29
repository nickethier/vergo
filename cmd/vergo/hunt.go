package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand/v2"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

// huntReport is the JSON result of vergo hunt.
type huntReport struct {
	Target string                    `json:"target"`
	Test   string                    `json:"test"`
	Status string                    `json:"status"`
	Seed   int64                     `json:"seed"`
	Hunt   *conformance.HuntProgress `json:"hunt,omitempty"`
	// Failure and Timeline describe the shortest run that Vergo found. Artifact
	// is its file, and Original the file of the run before it was shortened.
	Failure       *conformance.Failure       `json:"failure,omitempty"`
	Timeline      []conformance.TimelineStep `json:"timeline,omitempty"`
	Artifact      string                     `json:"artifact,omitempty"`
	Original      string                     `json:"original,omitempty"`
	ReplayCommand string                     `json:"replay_command,omitempty"`
}

// hangs is how long one run of the code may take in a hunt. Runs take
// milliseconds, because time in them is not real.
var hangs = time.Minute

func huntModule(root string, args []string, live io.Writer) (any, string, error) {
	f := flag.NewFlagSet("hunt", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	target := f.String("target", "", "go-conformance target")
	test := f.String("test", "", "MBT test listed in the target")
	limit := f.Duration("time", 10*time.Minute, "how long to search")
	seed := f.Int64("seed", 0, "seed of the first runs")
	steps := f.Int("steps", 0, "most steps in a run")
	if f.Parse(args) != nil || f.NArg() != 0 || *target == "" || *limit < time.Second || *seed < 0 || *steps < 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["hunt"]))
	}
	if *seed == 0 {
		*seed = 1 + rand.Int64N(1_000_000_000)
	}
	cfg, name, err := selectMBT(root, *target, *test, "")
	if err != nil {
		return nil, "", err
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	h := hunter{root: root, cfg: cfg, test: name, live: live, next: 30 * time.Second}
	h.dir, err = os.MkdirTemp("", "vergo-hunt-")
	if err != nil {
		return nil, "", err
	}
	defer os.RemoveAll(h.dir)
	if err := h.build(ctx); err != nil {
		return nil, "", err
	}
	// The settings also bind the file of a run that takes the process down.
	settings, output, err := h.run(ctx, conformance.ReplayRequest{Inspect: true, Campaign: true}, multiEngineTimeout, nil)
	if err != nil {
		return nil, "", fmt.Errorf("read the settings of %s: %w\n%s", name, err, clip(output, 4000))
	}
	if _, err := inspectedCampaign(root, h.pkgDir, settings); err != nil {
		return nil, "", err
	}
	report := huntReport{Target: cfg.Name, Test: name, Seed: *seed}
	r, output, err := h.run(ctx, conformance.ReplayRequest{Hunt: &conformance.Hunt{Time: *limit, Seed: *seed, Steps: *steps}}, 0, h.watch)
	if r.Hunt == nil {
		r.Hunt = h.progress()
	}
	report.Hunt = r.Hunt
	title := cfg.Name + " " + name + ": "
	switch {
	case ctx.Err() != nil:
		report.Status = "stopped"
		return report, title + "stopped early, and no run had failed\n" + report.summary(settings), errors.New("the hunt was stopped before its time was over")
	case err != nil:
		return h.takenDown(report, settings, output, err)
	case r.Status == "passed":
		report.Status = "passed"
		return report, title + "no run failed\n" + report.summary(settings), nil
	case r.Status == "model_violation" && r.Failure != nil:
		report.Status, report.Failure, report.Timeline = r.Status, r.Failure, r.Timeline
		return report, title + r.Failure.Headline() + "\n\n" + r.Failure.Text(r.Timeline) + "\n\n" + report.after(), errDivergence
	case (r.Status == "diverged" || r.Status == "driver_error") && r.Failure != nil && len(r.Found) > 0:
	default:
		return nil, "", errors.New("the test gave no valid result. Check that it uses the same Vergo version as this command")
	}

	report.Status, report.Failure, report.Timeline = r.Status, r.Failure, r.Timeline
	if err := h.save(&report, r.Found); err != nil {
		return nil, "", err
	}
	report.Original = report.Artifact
	h.say("Found a failure after %s. Looking for fewer steps.", plural(report.Hunt.Runs, "run"))
	result, human, err := replaySelected(root, cfg, name, report.Artifact, r.Found, 256)
	short, ok := result.(conformance.ReplayResult)
	if !errors.Is(err, errDivergence) || !ok {
		// Keep the failure. Code that behaves in another way each time cannot be
		// shortened, and the person needs to know that.
		human = title + r.Failure.Headline() + "\n\n" + r.Failure.Text(r.Timeline)
		if err != nil {
			human += "\n\nVergo could not look for fewer steps: " + err.Error()
		}
		human += "\nRun these steps again: " + report.ReplayCommand
		return report, human + "\n\n" + report.after(), errDivergence
	}
	if short.Artifact != "" {
		report.Artifact, report.ReplayCommand = short.Artifact, short.ReplayCommand
		if short.ReducedFailure != nil {
			report.Failure, report.Timeline = short.ReducedFailure, short.ReducedTimeline
		}
	} else {
		human += keepHint(report.ReplayCommand, filepath.ToSlash(report.Artifact))
	}
	return report, human + "\n\n" + report.after(), errDivergence
}

func (r huntReport) after() string {
	if r.Status == "hung" {
		return fmt.Sprintf("Found in run %d. Vergo gives a run %v before it says so. The seed was %d.", r.Hunt.Runs, hangs, r.Seed)
	}
	return fmt.Sprintf("Found after %s in %s. The seed was %d.", plural(r.Hunt.Runs, "run"), r.Hunt.Time.Round(time.Second), r.Seed)
}

func (r huntReport) summary(settings conformance.ReplayResult) string {
	p := r.Hunt
	if p.Runs == 0 {
		return "  It had not tried any runs yet."
	}
	text := fmt.Sprintf("  It tried %s of the model in %s, %d of them different, with up to %d steps each.", plural(p.Runs, "run"), p.Time.Round(time.Second), p.Distinct, p.Longest)
	if len(p.Untested) > 0 {
		text += "\n  ⚠ never tested, because no run reached them: " + strings.Join(p.Untested, ", ")
	}
	if len(settings.Observe) > 0 {
		text += "\n  It compared only " + strings.Join(settings.Observe, ", ") + "."
	}
	return text + fmt.Sprintf("\n  This is a test, not a proof. The seed was %d.", r.Seed)
}

// hunter runs one MBT test as a program of its own, so that Vergo can stop it
// and learn what it was doing.
type hunter struct {
	root   string
	cfg    manifest.Target
	test   string
	live   io.Writer
	dir    string // For temporary files.
	bin    string
	pkgDir string
	runs   int
	last   string        // The directory of the last run.
	next   time.Duration // When to report progress again.
}

func (h *hunter) say(format string, args ...any) {
	if h.live != nil {
		fmt.Fprintf(h.live, format+"\n", args...)
	}
}

func (h *hunter) build(ctx context.Context) error {
	list := exec.CommandContext(ctx, "go", "list", "-f", "{{.Dir}}", h.cfg.Package)
	list.Dir = h.root
	out, err := list.Output()
	if err != nil {
		return fmt.Errorf("find package %s: %w", h.cfg.Package, err)
	}
	h.pkgDir = strings.TrimSpace(string(out))
	h.bin = filepath.Join(h.dir, "hunt.test.exe") // Windows needs the suffix.
	args := []string{"test", "-c", "-o", h.bin}
	if h.cfg.RaceEnabled() {
		args = append(args, "-race")
	}
	cmd := exec.CommandContext(ctx, "go", append(args, h.cfg.Package)...)
	cmd.Dir = h.root
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build the test: %w\n%s", err, clip(string(out), 4000))
	}
	return nil
}

// errHang ends a run that does not finish.
var errHang = errors.New("the run did not finish")

// run gives the test one request. It stops the test after limit, unless that is
// zero, or when watch says so.
func (h *hunter) run(ctx context.Context, req conformance.ReplayRequest, limit time.Duration, watch func(dir string) error) (conformance.ReplayResult, string, error) {
	var r conformance.ReplayResult
	h.runs++
	dir := filepath.Join(h.dir, fmt.Sprint("run-", h.runs))
	h.last = dir
	if err := os.Mkdir(dir, 0o700); err != nil {
		return r, "", err
	}
	req.Target, req.Test = h.cfg.Name, h.test
	request, err := json.Marshal(req)
	if err != nil {
		return r, "", err
	}
	if err := os.WriteFile(filepath.Join(dir, "request.json"), request, 0o600); err != nil {
		return r, "", err
	}
	ctx, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	if limit > 0 {
		timer := time.AfterFunc(limit, func() { cancel(errHang) })
		defer timer.Stop()
	}
	cmd := exec.CommandContext(ctx, h.bin, "-test.run", exactTest(h.test), "-test.timeout", "0")
	cmd.Dir, cmd.WaitDelay = h.pkgDir, 5*time.Second
	cmd.Env = mbtEnv(h.cfg, dir, true)
	var output bytes.Buffer
	cmd.Stdout, cmd.Stderr = &output, &output
	if err := cmd.Start(); err != nil {
		return r, "", err
	}
	if watch != nil {
		done, ended := make(chan struct{}), make(chan struct{})
		defer func() { close(done); <-ended }()
		go func() {
			defer close(ended)
			for {
				select {
				case <-done:
					return
				case <-time.After(time.Second):
					if err := watch(dir); err != nil {
						cancel(err)
						return
					}
				}
			}
		}()
	}
	if err := cmd.Wait(); err != nil {
		if cause := context.Cause(ctx); cause != nil {
			err = cause
		}
		return r, output.String(), err
	}
	raw, err := os.ReadFile(filepath.Join(dir, "result.json"))
	if err != nil {
		return r, output.String(), fmt.Errorf("%s did not produce a result. Select a test that calls mbt.Run directly and is not skipped", h.test)
	}
	if err := json.Unmarshal(raw, &r); err != nil {
		return r, "", err
	}
	if r.Test != h.test || r.Target != h.cfg.Name {
		return r, "", errors.New("unexpected MBT test or target, check the Vergo test library version")
	}
	return r, "", nil
}

// watch reports progress, and finds a run that hangs.
func (h *hunter) watch(dir string) error {
	if info, err := os.Stat(filepath.Join(dir, conformance.HuntCurrentFile)); err == nil && time.Since(info.ModTime()) > hangs {
		return errHang
	}
	if p := h.progress(); p.Runs > 0 && p.Time > h.next {
		h.say("%s: %s, and none has failed yet", p.Time.Round(time.Second), plural(p.Runs, "run"))
		h.next = p.Time + max(30*time.Second, p.Time/4)
	}
	return nil
}

func (h *hunter) progress() *conformance.HuntProgress {
	var p conformance.HuntProgress
	if raw, err := os.ReadFile(filepath.Join(h.last, conformance.HuntProgressFile)); err == nil {
		_ = json.Unmarshal(raw, &p)
	}
	return &p
}

func (h *hunter) save(report *huntReport, data []byte) error {
	path, err := quint.WriteFailure(h.root, "mbt", "itf.json", data)
	if err != nil {
		return err
	}
	if report.Artifact, err = filepath.Rel(h.root, path); err != nil {
		return err
	}
	report.ReplayCommand = replayCommand(h.cfg.Name, h.test, filepath.ToSlash(report.Artifact))
	return nil
}

// takenDown explains a hunt in which the code ended the test process, for
// example with a panic in a goroutine of its own, or never came back.
func (h *hunter) takenDown(report huntReport, settings conformance.ReplayResult, output string, cause error) (any, string, error) {
	current, err := os.ReadFile(filepath.Join(h.last, conformance.HuntCurrentFile))
	number, path, ok := strings.Cut(string(current), " ")
	if err != nil || !ok {
		return nil, "", fmt.Errorf("the hunt failed: %w\n%s", cause, clip(output, 4000))
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, "", err
	}
	tr, err := itf.Parse(data)
	if err != nil {
		return nil, "", err
	}
	// The progress file can be a second behind.
	if report.Hunt.Runs, err = strconv.Atoi(number); err != nil {
		return nil, "", err
	}
	limit := hangs
	if errors.Is(cause, errHang) {
		limit = min(limit, 10*time.Second)
	}
	h.say("Run %d ended the test. Looking for the step that does it.", report.Hunt.Runs)
	// Shorter beginnings of the run show which step it is.
	fails := func(steps int) (bool, string, error) {
		part, err := conformance.AnnotateTrace(data, settings.Identity(), steps+1)
		if err != nil {
			return false, "", err
		}
		_, out, err := h.run(context.Background(), conformance.ReplayRequest{Trace: part}, limit, nil)
		exit := new(exec.ExitError)
		return errors.Is(err, errHang) || errors.As(err, &exit), out, nil
	}
	last := len(tr.States) - 1
	again, out, err := fails(last)
	if err != nil {
		return nil, "", err
	}
	if again {
		output = out
		low := 0 // Known to end well, or not tried.
		for last-low > 1 {
			middle := (low + last) / 2
			bad, out, err := fails(middle)
			if err != nil {
				return nil, "", err
			}
			if bad {
				last, output = middle, out
			} else {
				low = middle
			}
		}
	}
	part, err := conformance.AnnotateTrace(data, settings.Identity(), last+1)
	if err != nil {
		return nil, "", err
	}
	if err := h.save(&report, part); err != nil {
		return nil, "", err
	}
	report.Status = "crashed"
	report.Timeline = conformance.Timeline(tr, last)
	report.Failure = &conformance.Failure{Kind: conformance.FailPanic, Message: crashText(output)}
	title := "the code ended the test process"
	if strings.HasPrefix(report.Failure.Message, raceMark) {
		report.Status = "race"
		title = "the code has a data race"
	}
	if errors.Is(cause, errHang) {
		report.Status = "hung"
		report.Failure = &conformance.Failure{Kind: conformance.FailLeak, Message: "The code did not come back from this run. It may loop forever, or wait for something outside the test, such as a server that Reset started. vergo verify says where the code waits."}
		title = "the code never finished"
	}
	human := fmt.Sprintf("%s %s: %s\n\n%s", report.Target, report.Test, title, report.Failure.Text(report.Timeline))
	if !again {
		human += "\n\nThe same steps ended well the second time, so the failure also depends on something else, such as the order in which goroutines run."
	}
	return report, human + "\n\nRun these steps again: " + report.ReplayCommand + "\n\n" + report.after(), errDivergence
}

const raceMark = "WARNING: DATA RACE"

// crashText is the part of the output that says why Go ended the process.
func crashText(output string) string {
	start := -1
	for _, mark := range []string{"panic: ", "fatal error: ", raceMark} {
		if i := strings.Index(output, mark); i >= 0 && (start < 0 || i < start) {
			start = i
		}
	}
	if start < 0 {
		return "It printed:\n" + clip(strings.TrimSpace(output), 2000)
	}
	lines := strings.Split(strings.TrimSpace(output[start:]), "\n")
	if strings.HasPrefix(lines[0], raceMark) {
		lines = withoutHarness(lines)
		return strings.Join(lines[:min(len(lines), 40)], "\n") + "\n\n" + raceAdvice
	}
	return strings.Join(lines[:min(len(lines), 16)], "\n")
}

// withoutHarness drops the calls of a race report that belong to the test
// library. Each call takes two lines, its name and its place.
func withoutHarness(lines []string) []string {
	var out []string
	for i := 0; i < len(lines); i++ {
		call := strings.TrimSpace(lines[i])
		if i+1 < len(lines) && (strings.HasPrefix(call, library+"/mbt.") || strings.HasPrefix(call, "testing.") || strings.HasSuffix(call, ")") && strings.HasPrefix(strings.TrimSpace(lines[i+1]), "<autogenerated>")) {
			i++
			continue
		}
		out = append(out, lines[i])
	}
	return out
}

const raceAdvice = "If one of the two calls is in the test, guard the fields that Snapshot or a handler shares with a goroutine, for example with a sync.Mutex."

// testOutput is the part of a long output of go test that explains a failure.
func testOutput(output string) string {
	output = strings.TrimSpace(output)
	if !strings.Contains(output, raceMark) && len(output) <= 2000 {
		return output
	}
	for _, mark := range []string{"panic: ", "fatal error: ", raceMark} {
		if strings.Contains(output, mark) {
			return crashText(output)
		}
	}
	return clip(output, 2000)
}
