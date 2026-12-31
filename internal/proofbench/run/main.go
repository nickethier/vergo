// Command run measures isolated scalar goals. It has no access to Vergo's
// verification receipts. Run from the repository root with a pinned Lean.
package main

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/lean"
	bench "github.com/nickethier/vergo/internal/proofbench"
	"github.com/nickethier/vergo/internal/proofbench/logic"
)

type sample struct {
	Name         string `json:"name"`
	Mode         string `json:"mode"`
	Lifecycle    string `json:"lifecycle"`
	Trial        int    `json:"trial"`
	Digest       string `json:"digest"`
	Nodes        int    `json:"nodes"`
	SourceBytes  int    `json:"source_bytes"`
	PayloadBytes int    `json:"payload_bytes"`
	StartNS      int64  `json:"start_ns"`
	WallNS       int64  `json:"wall_ns"`
	bench.Response
}

type worker struct {
	cmd    *exec.Cmd
	in     io.WriteCloser
	out    *bufio.Reader
	cancel context.CancelFunc
}

func (w *worker) close() error {
	defer w.cancel()
	if err := w.in.Close(); err != nil {
		w.cancel()
	}
	return w.cmd.Wait()
}

func (w *worker) send(payload []byte) (bench.Response, error) {
	var r bench.Response
	if _, err := w.in.Write(append(payload, '\n')); err != nil {
		return r, err
	}
	line, err := w.out.ReadBytes('\n')
	if err != nil {
		return r, fmt.Errorf("reading Lean response %q: %w", line, err)
	}
	if err := json.Unmarshal(line, &r); err != nil {
		return r, fmt.Errorf("response %q: %w", line, err)
	}
	return r, nil
}

// Load a precompiled worker, so process cost excludes rebuilding the experiment itself.
func start(path, dir string) (*worker, int64, error) {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	cmd := exec.CommandContext(ctx, path, "-j1", "--run", "Start.lean")
	cmd.Dir = dir
	cmd.Env = lean.Environment()
	cmd.Stderr = os.Stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		cancel()
		return nil, 0, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		cancel()
		return nil, 0, err
	}
	w := &worker{cmd, in, bufio.NewReader(out), cancel}
	begin := time.Now()
	if err := cmd.Start(); err != nil {
		cancel()
		return nil, 0, err
	}
	r, err := w.send([]byte(`{"mode":"ping","source":"","goal":{"name":"","inputs":[],"nodes":[],"root":0}}`))
	if err != nil || r.Status != "ready" {
		cancel()
		_ = w.close()
		return nil, 0, fmt.Errorf("worker startup: %+v (%v)", r, err)
	}
	return w, time.Since(begin).Nanoseconds(), nil
}

type workload struct {
	caseInfo bench.Case
	request  bench.Request
	digest   string
}

func prepare(out *json.Encoder) ([]workload, error) {
	var cases []workload
	programs := map[string]*core.Program{}
	for _, c := range bench.Cases() {
		if c.Group != "scalar" {
			continue
		}
		if len(programs) == 0 {
			dir, err := filepath.Abs(c.Dir)
			if err != nil {
				return nil, err
			}
			t := time.Now()
			report, err := core.Rules(dir, nil, ".")
			if err != nil {
				return nil, err
			}
			if len(report.Errors) != 0 {
				return nil, fmt.Errorf("discovery errors: %v", report.Errors)
			}
			for _, rule := range report.Rules {
				programs[rule.Name] = rule.Program
			}
			if err := out.Encode(map[string]any{"mode": "load", "wall_ns": time.Since(t).Nanoseconds()}); err != nil {
				return nil, err
			}
		}
		p := programs[c.Name]
		if p == nil {
			return nil, fmt.Errorf("missing model %s", c.Name)
		}
		goal, err := logic.Lower(p)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", c.Name, err)
		}
		if goal.Name != c.Name {
			return nil, fmt.Errorf("unexpected goal %q", goal.Name)
		}
		src, err := logic.Source(goal)
		if err != nil {
			return nil, err
		}
		encoded, err := json.Marshal(goal)
		if err != nil {
			return nil, err
		}
		cases = append(cases, workload{c, bench.Request{Goal: goal, Source: src}, fmt.Sprintf("%x", sha256.Sum256(encoded))})
		// Amortize timer resolution for the short Go operations.
		const count = 200
		t := time.Now()
		for range count {
			if _, err := logic.Lower(p); err != nil {
				return nil, err
			}
		}
		lower := time.Since(t).Nanoseconds()
		t = time.Now()
		for range count {
			if _, err := logic.Source(goal); err != nil {
				return nil, err
			}
		}
		render := time.Since(t).Nanoseconds()
		if err := out.Encode(map[string]any{"mode": "lower", "name": c.Name, "nodes": len(goal.Nodes), "digest": cases[len(cases)-1].digest, "count": count, "lower_ns": lower, "render_ns": render, "source_bytes": len(src)}); err != nil {
			return nil, err
		}
	}
	if len(cases) == 0 {
		return nil, errors.New("empty corpus")
	}
	return cases, nil
}

func measure(out *json.Encoder, w *worker, c workload, mode, life string, trial int, startup int64) error {
	req := c.request
	req.Mode = mode
	payload, err := json.Marshal(req)
	if err != nil {
		return err
	}
	begin := time.Now()
	r, err := w.send(payload)
	ns := time.Since(begin).Nanoseconds()
	if err != nil {
		r.Status = "error"
		r.Detail = err.Error()
	}
	s := sample{Name: c.caseInfo.Name, Mode: mode, Lifecycle: life, Trial: trial, Digest: c.digest, Nodes: len(req.Goal.Nodes), SourceBytes: len(req.Source), PayloadBytes: len(payload) + 1, StartNS: startup, WallNS: ns, Response: r}
	if err := out.Encode(s); err != nil {
		return err
	}
	want := "checked"
	if mode == "compare" {
		want = "equal"
	} else if c.caseInfo.Expected == "broken" {
		want = "unproved"
	}
	if r.Status != want || (want == "unproved" && !strings.HasPrefix(r.Detail, "The prover found a counterexample")) {
		return fmt.Errorf("%s %s expected %s: %+v", s.Name, mode, want, r)
	}
	return nil
}

func run(repeats, cold int) (err error) {
	if repeats < 1 || cold < 0 {
		return errors.New("invalid repetition count")
	}
	out := json.NewEncoder(os.Stdout)
	path, err := lean.Resolve(context.Background())
	if err != nil {
		return err
	}
	version := exec.Command(path, "--version")
	version.Dir, version.Env = os.TempDir(), lean.Environment()
	ver, err := version.Output()
	if err != nil {
		return err
	}
	if !lean.MatchesVersion(string(ver)) {
		return fmt.Errorf("expected Lean %s: %s", lean.Version, ver)
	}
	if err := out.Encode(map[string]any{"mode": "environment", "lean": strings.TrimSpace(string(ver)), "go": runtime.Version(), "platform": runtime.GOOS + "/" + runtime.GOARCH, "schema": 1}); err != nil {
		return err
	}
	cases, err := prepare(out)
	if err != nil {
		return err
	}
	dir, err := os.MkdirTemp("", "proofbench-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	src, err := os.ReadFile("internal/proofbench/Worker.lean")
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "Worker.lean"), src, 0600); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "Start.lean"), []byte("import Worker\n"), 0600); err != nil {
		return err
	}
	compile := exec.Command(path, "-j1", "-o", "Worker.olean", "Worker.lean")
	compile.Dir, compile.Env = dir, lean.Environment()
	if log, err := compile.CombinedOutput(); err != nil {
		return fmt.Errorf("build worker: %w\n%s", err, log)
	}
	w, init, err := start(path, dir)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, w.close()) }()
	if err := out.Encode(map[string]any{"mode": "startup", "start_ns": init}); err != nil {
		return err
	}
	// Ensure comparison is sensitive to a wrong source and that requests
	// following an error can still use the worker.
	bad := cases[0].request
	bad.Source = "Eq Bool.false Bool.true"
	bad.Mode = "compare"
	payload, err := json.Marshal(bad)
	if err != nil {
		return err
	}
	mismatch, err := w.send(payload)
	if err != nil || mismatch.Status != "error" || !strings.Contains(mismatch.Detail, "goal mismatch") {
		return fmt.Errorf("mismatch control: %+v (%v)", mismatch, err)
	}
	for _, c := range cases {
		if err := measure(out, w, c, "compare", "preflight", 0, 0); err != nil {
			return err
		}
	}
	for trial := 0; trial <= repeats; trial++ {
		for i, c := range cases {
			modes := [2]string{"text", "direct"}
			if (trial+i)%2 != 0 {
				modes[0], modes[1] = modes[1], modes[0]
			}
			for _, mode := range modes {
				if err := measure(out, w, c, mode, "persistent", trial, 0); err != nil {
					return err
				}
			}
		}
	}
	for trial := 1; trial <= cold; trial++ {
		for _, c := range cases {
			fresh, init, err := start(path, dir)
			if err != nil {
				return err
			}
			err = measure(out, fresh, c, "text", "fresh", trial, init)
			if err = errors.Join(err, fresh.close()); err != nil {
				return err
			}
		}
	}
	return nil
}

func main() {
	repeats := flag.Int("repeat", 5, "warm repetitions per mode, excluding trial zero")
	cold := flag.Int("fresh", 1, "new Lean processes per case")
	flag.Parse()
	if err := run(*repeats, *cold); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
