package mbt

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

type batch struct {
	dir    string
	gen    *quint.GenerateResult
	traces []*itf.Trace // One for each of gen.TraceFiles.
	err    error
}

func (b *batch) read(ctx context.Context) {
	b.traces = make([]*itf.Trace, len(b.gen.TraceFiles))
	errs := make([]error, len(b.traces))
	var group sync.WaitGroup
	slots := make(chan struct{}, runtime.GOMAXPROCS(0))
	for i, path := range b.gen.TraceFiles {
		group.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			if errs[i] = ctx.Err(); errs[i] == nil {
				b.traces[i], errs[i] = itf.ReadFile(path)
			}
		})
	}
	group.Wait()
	b.err = errors.Join(errs...)
}

// hunt replays new random runs until one fails or the time is over. It keeps no
// evidence for vergo verify.
func hunt[S any](t *testing.T, cfg Config[S], dir string, req conformance.Hunt) (conformance.ReplayResult, error) {
	r := replayConfig(cfg, os.Getenv(conformance.EnvTarget), t.Name(), "")
	plan, err := Plan(cfg)
	if err != nil {
		return r, err
	}
	if plan.Traces == 0 {
		return r, errors.New("this test only replays saved runs. A hunt needs a Spec, and no SavedOnly")
	}
	if r.SpecSHA256, _, err = quint.SpecClosureSHA256(cfg.Spec); err != nil {
		return r, err
	}
	runner, err := quint.Resolve()
	if err != nil {
		return r, err
	}
	if _, err := runner.Version(t.Context()); err != nil {
		return r, err
	}

	start := time.Now()
	ctx, cancel := context.WithDeadline(t.Context(), start.Add(req.Time))
	// Quint works on the next batch while the code runs this one.
	batches := make(chan batch)
	finished := make(chan struct{})
	defer func() { cancel(); <-finished }()
	go func() {
		defer close(finished)
		defer close(batches)
		for i := range int64(1 << 40) {
			b := batch{dir: filepath.Join(dir, fmt.Sprint("batch-", i))}
			b.gen, b.err = runner.GenerateMBT(ctx, quint.GenerateOpts{
				Spec: cfg.Spec, Main: cfg.Module, Invariant: cfg.Invariant, OutDir: b.dir,
				Traces: huntRuns(i), MaxSteps: huntSteps(plan.MaxSteps, req.Steps, i), Seed: fmt.Sprint(req.Seed + i),
			})
			if b.err == nil {
				b.read(ctx)
			}
			select {
			case batches <- b:
			case <-ctx.Done():
				return
			}
			if b.err != nil {
				return
			}
		}
	}()

	progress := conformance.HuntProgress{}
	r.Hunt = &progress
	r.Status = "passed"
	seen := map[string]bool{}
	reached := map[string]bool{}
	var bound []string
	saved := time.Time{}
	save := func() error {
		progress.Time = time.Since(start)
		progress.Untested = nil
		for _, action := range bound {
			if !reached[action] {
				progress.Untested = append(progress.Untested, action)
			}
		}
		saved = time.Now()
		return writeProgress(dir, progress)
	}
	current := filepath.Join(dir, conformance.HuntCurrentFile)
	for b := range batches {
		if ctx.Err() != nil {
			break
		}
		if violation := new(quint.InvariantError); errors.As(b.err, &violation) {
			r.Status = "model_violation"
			r.Failure, r.Timeline = explainViolation(violation, cfg.Invariant)
			return r, save()
		}
		if b.err != nil {
			return r, b.err
		}
		for i, tr := range b.traces {
			if ctx.Err() != nil {
				break
			}
			path := b.gen.TraceFiles[i]
			if err := os.WriteFile(current, fmt.Appendf(nil, "%d %s", progress.Runs+1, path), 0o600); err != nil {
				return r, err
			}
			res := replayTrace(t, "hunt", "", progress.Runs, tr, cfg)
			progress.Runs++
			progress.Steps += res.Steps
			progress.Longest = max(progress.Longest, res.Steps)
			// Part of the digest is enough to count, and keeps a long hunt small.
			if key := tr.ExecutionSHA256()[:16]; !seen[key] {
				seen[key] = true
				progress.Distinct++
			}
			if res.bound != nil {
				bound = res.bound
			}
			for _, s := range tr.States[1 : res.Steps+1] {
				reached[s.Action] = true
			}
			if !res.OK() {
				return r, errors.Join(found(cfg, &r, path, b.gen.Seed, tr, res), save())
			}
			// The race detector fails the test and lets the run go on. The command
			// finds the run in the current file, as for code that ends the process.
			if t.Failed() {
				return r, errors.Join(errors.New("the run failed the test"), save())
			}
			if time.Since(saved) > time.Second {
				if err := save(); err != nil {
					return r, err
				}
			}
		}
		// Waiting for Quint does not count as a run that hangs.
		if err := errors.Join(os.Remove(current), os.RemoveAll(b.dir)); err != nil {
			return r, err
		}
	}
	if progress.Runs == 0 {
		return r, errors.New("the time was over before Quint had generated any runs. Set a longer -time")
	}
	after, _, err := quint.SpecClosureSHA256(cfg.Spec)
	if err != nil || after != r.SpecSHA256 {
		return r, errors.New("the model changed during the hunt")
	}
	return r, save()
}

// huntRuns is how many runs Quint generates at once. The first batches are small,
// so that a common bug shows up soon. The size depends only on the batch, so that
// a seed always leads to the same runs.
func huntRuns(batch int64) int {
	if batch < 3 {
		return 100
	}
	return 300
}

// huntSteps also tries runs that are longer than in the test, because some bugs
// need many steps.
func huntSteps(test, fixed int, batch int64) int {
	if fixed > 0 {
		return fixed
	}
	return test << (batch % 3)
}

func found[S any](cfg Config[S], r *conformance.ReplayResult, path, seed string, tr *itf.Trace, res TraceResult) error {
	r.Status, r.Steps, r.Executed = "diverged", len(tr.States)-1, res.Steps
	if res.DriverErr != nil {
		r.Status = "driver_error"
	}
	r.Failure, r.Timeline = explainFailure(res, tr)
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	p := r.Identity()
	p.Seed = seed
	r.Found, err = conformance.AnnotateTrace(data, p, 0)
	return err
}

func writeProgress(dir string, p conformance.HuntProgress) error {
	data, err := json.Marshal(p)
	if err != nil {
		return err
	}
	// The command reads the file at any time, so replace it in one step.
	path := filepath.Join(dir, conformance.HuntProgressFile)
	if err := os.WriteFile(path+".new", data, 0o600); err != nil {
		return err
	}
	return os.Rename(path+".new", path)
}
