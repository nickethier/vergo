package incremental

import (
	"context"
	"crypto/sha256"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func proofRequest(t *testing.T) engine.Request {
	t.Helper()
	goal, err := logic.New(testcases.Inverse(logic.BV8))
	if err != nil {
		t.Fatal(err)
	}
	return engine.Request{ID: t.Name(), Goal: goal, Allowed: engine.Native | engine.Lean, Policy: engine.RequireNative, Budget: time.Minute}
}

func TestEvidenceRecheck(t *testing.T) {
	r := proofRequest(t)
	opts := Options{CacheDir: t.TempDir(), Policy: r.Policy}
	cold, err := verifyArtifact(t.Context(), opts, r, engine.Native)
	if err != nil || cold.Reused || cold.Native == nil || cold.Status != engine.Candidate || !strings.Contains(cold.NativeBuild, runtime.Version()) {
		t.Fatal(cold, err)
	}
	digest := cold.Native.ArtifactDigest
	cold.NativeBuild = "different checker"
	cold.Native.ArtifactDigest = [32]byte{}
	r.ID += "-warm"
	warm, err := verifyArtifact(t.Context(), opts, r, engine.Native)
	if err != nil || !warm.Reused || !bound(r, engine.Native, warm) || warm.Native.ArtifactDigest != digest || warm.NativeBuild != nativeBuild {
		t.Fatal(warm, err)
	}

	// The bytes are intact and the envelope is well formed. The derivation
	// omits the final step, so a digest check without replay would be unsafe.
	wire := testcases.Proof(r.Goal, testcases.Step(format.Cancel, 3))
	bad := engine.Artifact{Format: native.Format, Bytes: wire}
	if err := saveArtifact(opts.CacheDir, r.Goal, bad); err != nil {
		t.Fatal(err)
	}
	for _, policy := range []engine.Policy{engine.RequireNative, engine.RequireReplay} {
		r.Policy, opts.Policy = policy, policy
		opts.Lean = &leanengine.Adapter{} // failure precedes worker dispatch
		e, err := verifyArtifact(t.Context(), opts, r, engine.Native)
		if !errors.Is(err, ErrInvalid) || !e.Reused || e.Native != nil || e.Replay != nil {
			t.Fatal(e, err)
		}
	}
	r.Policy, opts.Policy = engine.RequireLean, engine.RequireLean
	if err := saveArtifact(opts.CacheDir, r.Goal, engine.Artifact{Format: leanengine.Format, Bytes: []byte("True\tby trivial")}); err != nil {
		t.Fatal(err)
	}
	e, err := verifyArtifact(t.Context(), opts, r, engine.Lean)
	if !errors.Is(err, ErrInvalid) || !errors.Is(err, leanengine.ErrInvalid) || !e.Reused || e.Lean != nil {
		t.Fatal(e, err)
	}
}

func TestEvidenceLimit(t *testing.T) {
	r := proofRequest(t)
	opts := Options{CacheDir: t.TempDir(), Policy: r.Policy}
	if err := saveArtifact(opts.CacheDir, r.Goal, engine.Artifact{Format: native.Format, Bytes: testcases.Header(r.Goal, 1<<20)}); err != nil {
		t.Fatal(err)
	}
	e, err := verifyArtifact(t.Context(), opts, r, engine.Native)
	if !errors.Is(err, logic.ErrLimit) || errors.Is(err, ErrInvalid) || e.Native != nil {
		t.Fatal(e, err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := verifyArtifact(ctx, opts, r, engine.Native); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
}

func TestEvidencePolicyUpgrade(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("requires Lean 4.22.0")
	}
	a, err := leanengine.New(t.Context(), leanengine.Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer a.Close()
	opts := Options{CacheDir: t.TempDir(), Lean: a}
	r := proofRequest(t)
	run := func(id string, policy engine.Policy, k engine.Kind, hit bool) Evidence {
		t.Helper()
		r.ID, r.Policy, opts.Policy = id, policy, policy
		e, err := verifyArtifact(t.Context(), opts, r, k)
		if err != nil || e.Reused != hit || e.Status != engine.Candidate || !bound(r, k, e) {
			t.Fatalf("%s: %+v %v", id, e, err)
		}
		return e
	}
	n := run("native", engine.RequireNative, engine.Native, false)
	l := run("lean", engine.RequireLean, engine.Lean, false)
	env, build, digest := l.Lean.Environment, l.Lean.LeanBuild, l.Lean.ArtifactDigest
	// Simulate stale evidence from a different toolchain and audit.
	l.Lean.Environment = sha256.Sum256([]byte("old imports"))
	l.Lean.LeanBuild = "old build"
	l.Lean.Stats.Audit = ""
	bothN := run("both-native", engine.RequireBoth, engine.Native, true)
	bothL := run("both-lean", engine.RequireBoth, engine.Lean, true)
	if *bothN.Native != *n.Native || bothL.Lean.Environment != env || bothL.Lean.LeanBuild != build || bothL.Lean.ArtifactDigest != digest {
		t.Fatal("stale check metadata")
	}
	replay := run("replay", engine.RequireReplay, engine.Native, true)
	if replay.Native != nil || replay.Lean != nil || replay.Replay.Native != *n.Native || replay.Replay.Lean.ArtifactDigest == digest {
		t.Fatal("independent proof substituted for replay")
	}

	// A cached candidate cannot bypass the pinned version check when
	// selecting the next worker, even after successful verification.
	if runtime.GOOS != "windows" {
		t.Run("changed toolchain", func(t *testing.T) {
			root := t.TempDir()
			bin := filepath.Join(root, "bin")
			if err := os.Mkdir(bin, 0700); err != nil {
				t.Fatal(err)
			}
			t.Setenv("PATH", bin)
			t.Setenv("VERGO_HOME", root)
			t.Setenv("HOME", root)
			if err := os.WriteFile(filepath.Join(bin, "lean"), []byte("#!/bin/sh\nif [ \"$1\" = --print-prefix ]; then echo \"$HOME\"; else echo wrong; fi\n"), 0700); err != nil {
				t.Fatal(err)
			}
			other, err := leanengine.New(t.Context(), leanengine.Persistent)
			if err == nil || other != nil || !strings.Contains(err.Error(), "unexpected Lean build") {
				t.Fatal(err)
			}
			changed := opts
			changed.Lean = other
			r.ID = "changed-replay"
			if e, err := verifyArtifact(t.Context(), changed, r, engine.Native); err == nil || e.Replay != nil {
				t.Fatal(e, err)
			}
		})
	}
	// Cached artifacts alone cannot satisfy a check without a live adapter.
	if err := a.Close(); err != nil {
		t.Fatal(err)
	}
	for _, policy := range []engine.Policy{engine.RequireLean, engine.RequireReplay} {
		r.Policy, opts.Policy = policy, policy
		k := engine.Lean
		if policy == engine.RequireReplay {
			k = engine.Native
		}
		e, err := verifyArtifact(t.Context(), opts, r, k)
		if err == nil || errors.Is(err, ErrInvalid) || !e.Reused || e.Lean != nil || e.Replay != nil {
			t.Fatal(e, err)
		}
	}
}
