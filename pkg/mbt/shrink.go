package mbt

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// shrinkTime is how long a search may take before it starts another round.
const shrinkTime = 45 * time.Second

// shrinker looks for shorter runs of the model that fail in the same way.
type shrinker[S any] struct {
	t      *testing.T
	cfg    Config[S]
	runner *quint.Runner
	want   TraceResult
	budget int // Replays that are left.
	tried  map[string]bool

	// The shortest failing run so far, which ends after steps steps.
	best  *itf.Trace
	raw   []byte
	steps int
	seed  string // Of the run, if Quint alone can find it again.
	note  string // Why the search ended early.
}

// shrink shortens a run that failed with want. The states of a trace belong to
// the steps before them, so it never cuts steps out of a trace. Quint computes
// every candidate.
func (s *shrinker[S]) shrink() error {
	start := time.Now()
	if s.steps <= 1 {
		return nil
	}
	// New short runs are cheap, and often find the bug sooner.
	if err := s.search(); err != nil {
		return err
	}
	// Start with long pieces. The candidates are random, so give up only after
	// two rounds of single steps without luck.
	size := s.steps - 1
	for round, last := 1, false; s.steps > 1 && s.budget > 0 && time.Since(start) < shrinkTime; round++ {
		size = max(1, min(size, s.steps-1))
		shorter, err := s.remove(round, size)
		switch {
		case err != nil:
			return err
		case shorter:
			last = false
		case size > 1:
			size /= 2
		case last:
			return nil
		default:
			last = true
		}
	}
	if s.steps > 1 && s.note == "" {
		s.note = "The search reached its limit. Run vergo shrink on the new file to go on."
		if s.budget <= 0 {
			s.note = "The search used up its -budget. A larger one, up to 1024, can find fewer steps."
		}
	}
	return nil
}

// search tries new random runs that are shorter.
func (s *shrinker[S]) search() error {
	n := max(1, min(100, s.budget/2))
	gen, err := s.runner.GenerateMBT(s.t.Context(), quint.GenerateOpts{
		Spec: s.cfg.Spec, Main: s.cfg.Module, Invariant: s.cfg.Invariant, OutDir: s.t.TempDir(),
		Traces: n, MaxSamples: n, MaxSteps: s.steps - 1, Seed: "1",
	})
	if err != nil {
		return err
	}
	for _, path := range gen.TraceFiles {
		c, err := readCandidate(path)
		if err != nil {
			return err
		}
		if s.try(c) {
			s.seed = gen.Seed
		}
	}
	return nil
}

// remove tries the best run again without pieces of size steps.
func (s *shrinker[S]) remove(round, size int) (bool, error) {
	opts := quint.ReplanOpts{
		Spec: s.cfg.Spec, Main: s.cfg.Module, Invariant: s.cfg.Invariant, OutDir: s.t.TempDir(),
		Plans: shorterPlans(s.steps, size), Seed: fmt.Sprint(round),
	}
	// Plans and choices are random, so every plan needs several samples.
	opts.Samples = min(max(8*len(opts.Plans), 50), 1200)
	for _, st := range s.best.States[1 : s.steps+1] {
		picks := map[string]any{}
		for _, name := range st.Picks.Keys() {
			picks[name], _ = st.Picks.Raw(name)
		}
		opts.Steps = append(opts.Steps, quint.PlannedStep{Action: st.Action, Picks: picks})
	}
	gen, err := s.runner.Replan(s.t.Context(), opts)
	if err != nil {
		// Some models have a step that Vergo cannot steer.
		s.note = fmt.Sprintf("Vergo could not leave out single steps of this model, and only tried new random runs: %v", err)
		s.budget = 0
		return false, nil
	}
	for _, path := range gen.TraceFiles {
		c, err := readCandidate(path)
		if err != nil {
			return false, err
		}
		if s.try(c) {
			s.seed = ""
			return true, nil
		}
	}
	return false, nil
}

type candidate struct {
	trace *itf.Trace
	raw   []byte
}

func readCandidate(path string) (candidate, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return candidate{}, err
	}
	tr, err := itf.Parse(data)
	return candidate{tr, data}, err
}

// try replays c, and keeps it if it fails in the same way after fewer steps.
func (s *shrinker[S]) try(c candidate) bool {
	sum := c.trace.ExecutionSHA256()
	if s.budget <= 0 || s.tried[sum] {
		return false
	}
	s.tried[sum] = true
	s.budget--
	got := replayTrace(s.t, "candidate", "", len(s.tried), c.trace, s.cfg)
	if got.Steps < 1 || got.Steps >= s.steps || !sameFailure(got, s.want) {
		return false
	}
	s.best, s.raw, s.steps = c.trace, c.raw, got.Steps
	return true
}

// shorterPlans lists ways to leave size steps in a row out of a run with n
// steps. The last step stays, because it is the one that fails.
func shorterPlans(n, size int) [][]int {
	var plans [][]int
	seen := map[string]bool{}
	without := func(drop func(int) bool) {
		var plan []int
		for i := range n {
			if i == n-1 || !drop(i) {
				plan = append(plan, i)
			}
		}
		if key := fmt.Sprint(plan); len(plan) < n && !seen[key] {
			seen[key] = true
			plans = append(plans, plan)
		}
	}
	for from := 0; from < n-1; from += max(1, size/2) {
		without(func(i int) bool { return i >= from && i < from+size })
	}
	// Steps often belong in pairs, such as a message and its arrival.
	if size == 1 && n <= 20 {
		for a := range n - 1 {
			for b := range a {
				without(func(i int) bool { return i == a || i == b })
			}
		}
	}
	return plans
}

var digits = regexp.MustCompile(`[0-9]+`)

// sameFailure reports whether two runs fail after the same action, in the same
// variables or with the same error. The values may differ, because a shorter run
// can use the first order where the longer one used the third.
func sameFailure(a, b TraceResult) bool {
	if x, y := a.DriverErr, b.DriverErr; x != nil || y != nil {
		return x != nil && y != nil && a.Mismatch == nil && b.Mismatch == nil && x.Action == y.Action && x.Phase == y.Phase &&
			digits.ReplaceAllString(x.Err.Error(), "0") == digits.ReplaceAllString(y.Err.Error(), "0")
	}
	x, y := a.Mismatch, b.Mismatch
	return x != nil && y != nil && x.Action == y.Action && slices.Equal(differing(x), differing(y))
}

// differing lists the variables of a mismatch.
func differing(m *Mismatch) []string {
	var names []string
	for _, d := range m.Diffs {
		name := d.Path
		if i := strings.IndexAny(name, ".["); i > 0 {
			name = name[:i]
		}
		names = append(names, name)
	}
	slices.Sort(names)
	return slices.Compact(names)
}

// shrinkFailure fills in the parts of r about a shorter run. res is the replay
// of tr that failed.
func shrinkFailure[S any](t *testing.T, cfg Config[S], req conformance.ReplayRequest, r *conformance.ReplayResult, p conformance.Provenance, tr *itf.Trace, res TraceResult) error {
	again, err := itf.Parse(req.Trace)
	if err != nil {
		return err
	}
	if got := replayTrace(t, "replay", "", 0, again, cfg); got.Steps != res.Steps || !repeats(got, res) {
		return errors.New("the failure did not reproduce: the same steps ended in another way the second time. It also depends on something other than the steps, such as the order in which goroutines run, or a clock outside the test")
	}
	s := shrinker[S]{t: t, cfg: cfg, want: res, budget: req.Budget, tried: map[string]bool{}, best: tr, raw: req.Trace, steps: res.Steps, seed: p.Seed}
	if s.steps > 1 && cfg.Spec != "" {
		if s.runner, err = quint.Resolve(); err != nil {
			return err
		}
		if _, err := s.runner.Version(t.Context()); err != nil {
			return err
		}
		if err := s.shrink(); err != nil {
			return err
		}
		after, _, err := quint.SpecClosureSHA256(cfg.Spec)
		if err != nil || after != p.SpecSHA256 {
			return errors.New("model changed while shrinking")
		}
		r.Attempts, r.Note = len(s.tried), s.note
	}
	if s.steps >= r.Steps || s.steps < 1 && !cfg.AllowZeroSteps {
		return nil
	}
	p.Seed = s.seed
	data, err := conformance.AnnotateTrace(s.raw, p, s.steps+1)
	if err != nil {
		return err
	}
	final, err := itf.Parse(data)
	if err != nil {
		return err
	}
	got := replayTrace(t, "reduced", "", 0, final, cfg)
	if got.Steps != s.steps || !sameFailure(got, res) {
		return errors.New("the shorter run did not fail again")
	}
	r.ReducedSteps, r.Reduced = s.steps, json.RawMessage(data)
	r.ReducedFailure, r.ReducedTimeline = explainFailure(got, final)
	return nil
}

// repeats is stricter than sameFailure. The same steps must give the same values.
func repeats(a, b TraceResult) bool {
	return sameFailure(a, b) && (a.Mismatch == nil || slices.Equal(a.Mismatch.Diffs, b.Mismatch.Diffs))
}
