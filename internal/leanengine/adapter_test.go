package leanengine

import (
	"bufio"
	"context"
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

func example(t *testing.T, premise bool) engine.Request {
	t.Helper()
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}}
	if premise {
		s.Assumptions = []uint32{0}
	}
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return engine.Request{ID: "demo", Goal: o, Allowed: engine.Lean, Budget: 30 * time.Second, Policy: engine.RequireBoth}
}

func TestGoalAndCandidate(t *testing.T) {
	r := example(t, true)
	artifact, e := render(r.Goal)
	if e != nil || artifact != "∀ (x0 : Bool), Eq x0 Bool.true → Eq x0 Bool.true\t"+script {
		t.Fatal(artifact, e)
	}
	c := r.Reply(engine.Lean, engine.Candidate, "")
	c.Artifact = &engine.Artifact{Format: Format, Bytes: []byte(artifact)}
	a := new(Adapter)
	noHyp := example(t, false)
	for _, change := range []func(*engine.Attempt){
		func(c *engine.Attempt) { c.RequestID = "another" },
		func(c *engine.Attempt) { c.Artifact.Format = "unknown" },
		func(c *engine.Attempt) { c.Artifact.Bytes = []byte("True\tby trivial") },
		func(c *engine.Attempt) { c.ObligationID = noHyp.Goal.ID() },
	} {
		x := c
		artifactCopy := *x.Artifact
		x.Artifact = &artifactCopy
		change(&x)
		if v, e := a.Check(t.Context(), r, x); e == nil || v != (Check{}) {
			t.Fatal("accepted mutation")
		}
	}
	c.ObligationID = noHyp.Goal.ID()
	if _, e := a.Check(t.Context(), noHyp, c); e == nil {
		t.Fatal("accepted stale artifact after rebinding")
	}
	s := r.Goal.Spec()
	for i := range uint32(24) {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{i, i}})
		s.Conclusion = i + 1
	}
	o, e := logic.New(s)
	if e != nil {
		t.Fatal(e)
	}
	if _, e = render(o); !errors.Is(e, logic.ErrLimit) {
		t.Fatal("unbounded DAG expansion")
	}
	r.Goal = o
	if result, err := engine.Execute(t.Context(), r, engine.Lean, a); err != nil || result.Status != engine.Unsupported {
		t.Fatal("over-budget expansion reached worker", err, result.Status)
	}
}

func TestInvalidReplies(t *testing.T) {
	for _, line := range []string{
		"id\tchecked",
		"id\tchecked\t0\t0\t'checked' depends on axioms: [propext, sorryAx]",
		"id\tchecked\t0\t0\t'checked' depends on axioms: [Lean.ofReduceBool]",
		"id\tchecked\t-1\t0\t'checked' depends on axioms: [propext]",
		"old\tchecked\t0\t0\t'checked' depends on axioms: [propext]",
	} {
		if err := parse(line, "id", &Stats{}); err == nil {
			t.Fatal(line)
		}
	}
	for _, data := range []string{"one\ntwo\n", strings.Repeat("x", 5000) + "\n", "missing newline"} {
		w := worker{out: bufio.NewReader(strings.NewReader(data))}
		if _, err := w.line(); err == nil {
			t.Fatal("invalid frame")
		}
	}
}

func TestRetirement(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("uses POSIX shell test worker")
	}
	a := &Adapter{dir: t.TempDir(), mode: Persistent, gate: make(chan struct{}, 1)}
	a.gate <- struct{}{}
	t.Cleanup(func() { a.Close() })
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	launch := func(name, body string) {
		a.exe = filepath.Join(a.dir, name)
		if err := os.WriteFile(a.exe, []byte("#!/bin/sh\necho ready\nread -r token rest\n"+body+"\n"), 0700); err != nil {
			t.Fatal(err)
		}
	}
	const reject = "printf '%s\\tunknown\\n' \"$token\""
	launch("die", "exit 1")
	r := example(t, true)
	run := func(ctx context.Context, want engine.Status) {
		t.Helper()
		result, err := engine.Execute(ctx, r, engine.Lean, a)
		if err != nil || result.Status != want {
			t.Fatalf("%+v %v", result, err)
		}
		if want != engine.Unknown && a.worker != nil {
			t.Fatal("worker survived")
		}
	}
	run(ctx, engine.Error)
	launch("forbidden", `printf "%s\tchecked\t1\t2\t'checked' depends on axioms: [sorryAx]\n" "$token"`)
	if result, err := engine.Execute(ctx, r, engine.Lean, a); err != nil || result.Status != engine.Error || !result.InvalidEvidence || a.worker != nil {
		t.Fatalf("lost audit failure: %+v %v", result, err)
	}
	text, err := render(r.Goal)
	if err != nil {
		t.Fatal(err)
	}
	candidate := r.Reply(engine.Lean, engine.Candidate, "")
	candidate.Artifact = &engine.Artifact{Format: Format, Bytes: []byte(text)}
	if _, err := a.Check(ctx, r, candidate); !errors.Is(err, ErrInvalid) || a.worker != nil {
		t.Fatalf("lost audit failure on recheck: %v", err)
	}
	launch("hang", "echo \"$token\" >old; while read -r line; do :; done")
	stopCtx, stop := context.WithCancel(ctx)
	defer stop()
	go func() {
		for {
			if _, err := os.Stat(filepath.Join(a.dir, "old")); err == nil {
				stop()
				return
			}
			select {
			case <-time.After(time.Millisecond):
			case <-stopCtx.Done():
				return
			}
		}
	}()
	run(stopCtx, engine.Cancelled)
	launch("late", "read -r token <old; "+reject)
	run(ctx, engine.Error)
	launch("timeout", "while read -r line; do :; done")
	short, stopShort := context.WithTimeout(ctx, 50*time.Millisecond)
	defer stopShort()
	run(short, engine.Timeout)
	launch("restart", reject)
	run(ctx, engine.Unknown)
	if a.worker == nil {
		t.Fatal("missing replacement")
	}
}

func TestWrongInstallation(t *testing.T) {
	if _, err := New(t.Context(), "unsupported"); err == nil {
		t.Fatal("unexpected mode")
	}
	if runtime.GOOS == "windows" {
		t.Skip("uses POSIX shell test worker")
	}
	root := t.TempDir()
	bin := filepath.Join(root, "bin")
	if err := os.Mkdir(bin, 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin)
	t.Setenv("HOME", root)
	t.Setenv("VERGO_HOME", root)
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte("#!/bin/sh\nif [ \"$1\" = --print-prefix ]; then echo \"$HOME\"; else echo wrong; fi\n"), 0700); err != nil {
		t.Fatal(err)
	}
	if _, err := New(t.Context(), Fresh); err == nil || !strings.Contains(err.Error(), "unexpected Lean build") {
		t.Fatal(err)
	}
}
