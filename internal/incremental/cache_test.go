package incremental

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"sync"
	"testing"

	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func TestCacheBinding(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "entries")
	tc := testcases.Cases()[0]
	a := engine.Artifact{Format: native.Format, Bytes: tc.Wire}
	miss := func(dir string, o *logic.Obligation, format string) {
		t.Helper()
		if got, err := loadArtifact(dir, o, format); err != nil || got != nil {
			t.Fatalf("expected miss: %v, %v", got, err)
		}
	}
	miss(dir, tc.Goal, a.Format)
	miss("", nil, "")
	if err := saveArtifact("", nil, engine.Artifact{}); err != nil {
		t.Fatal(err)
	}
	if err := saveArtifact(dir, tc.Goal, a); err != nil {
		t.Fatal(err)
	}
	path, _, err := cacheKey(dir, tc.Goal, a.Format)
	if err != nil || filepath.Dir(path) != dir {
		t.Fatal(path, err)
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	hit, err := loadArtifact(dir, tc.Goal, a.Format)
	if err != nil || hit == nil || hit.Format != a.Format || !bytes.Equal(hit.Bytes, a.Bytes) {
		t.Fatal(hit, err)
	}

	// Even moving a whole well-formed record to the new key must fail.
	substitute := func(o *logic.Obligation, format string) {
		t.Helper()
		miss(dir, o, format)
		dst, _, err := cacheKey(dir, o, format)
		if err != nil || filepath.Dir(dst) != dir {
			t.Fatal(dst, err)
		}
		if err := os.WriteFile(dst, raw, 0600); err != nil {
			t.Fatal(err)
		}
		if got, err := loadArtifact(dir, o, format); !errors.Is(err, ErrInvalid) || got != nil {
			t.Fatal("accepted substitution", got, err)
		}
	}
	substitute(tc.Goal, "../vergo.certificate/v2")
	for _, change := range []func(*logic.Spec){
		func(s *logic.Spec) { s.Width = 32 },
		func(s *logic.Spec) { s.Dependencies = []logic.ID{{1}} },
		func(s *logic.Spec) { s.Assumptions = []uint32{s.Conclusion} },
	} {
		s := tc.Goal.Spec()
		change(&s)
		other, err := logic.New(s)
		if err != nil {
			t.Fatal(err)
		}
		substitute(other, a.Format)
	}
}

func TestCacheCorruption(t *testing.T) {
	dir := t.TempDir()
	tc := testcases.Cases()[0]
	a := engine.Artifact{Format: native.Format, Bytes: tc.Wire}
	if err := saveArtifact(dir, tc.Goal, a); err != nil {
		t.Fatal(err)
	}
	path, prefix, err := cacheKey(dir, tc.Goal, a.Format)
	if err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	reject := func(b []byte) {
		t.Helper()
		if err := os.WriteFile(path, b, 0600); err != nil {
			t.Fatal(err)
		}
		if got, err := loadArtifact(dir, tc.Goal, a.Format); !errors.Is(err, ErrInvalid) || got != nil {
			t.Fatalf("accepted %d-byte corruption: %v, %v", len(b), got, err)
		}
	}
	for _, n := range []int{0, 1, len(prefix) - 1, len(prefix), len(raw) - 1} {
		reject(raw[:n])
	}
	for _, i := range []int{0, len(prefix) - 1, len(prefix), len(raw) - 1} {
		bad := bytes.Clone(raw)
		bad[i] ^= 1
		reject(bad)
	}
	reject(append(raw, 0))
	reject(make([]byte, len(raw)+maxArtifactBytes))
	if err := os.Remove(path); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(path, 0700); err != nil {
		t.Fatal(err)
	}
	if got, err := loadArtifact(dir, tc.Goal, a.Format); !errors.Is(err, ErrInvalid) || got != nil {
		t.Fatal(got, err)
	}
	if err := saveArtifact(dir, tc.Goal, a); err == nil {
		t.Fatal("replaced directory")
	}
	files, err := os.ReadDir(dir)
	if err != nil || len(files) != 1 {
		t.Fatal("leaked temporary files", files, err)
	}
}

func TestCacheConcurrentReplacement(t *testing.T) {
	dir := t.TempDir()
	goal := testcases.Cases()[0].Goal
	var writers sync.WaitGroup
	for i := range 8 {
		writers.Go(func() {
			payload := bytes.Repeat([]byte{byte(i)}, 16384)
			for range 5 {
				if err := saveArtifact(dir, goal, engine.Artifact{Format: native.Format, Bytes: payload}); err != nil {
					t.Error(err)
					return
				}
				got, err := loadArtifact(dir, goal, native.Format)
				if err != nil || got == nil || len(got.Bytes) != len(payload) || !bytes.Equal(got.Bytes, bytes.Repeat(got.Bytes[:1], len(payload))) {
					t.Error("partial read", err)
					return
				}
			}
		})
	}
	writers.Wait()
	files, err := os.ReadDir(dir)
	if err != nil || len(files) != 1 {
		t.Fatal(files, err)
	}
}

func TestCacheLimits(t *testing.T) {
	dir := t.TempDir()
	tc := testcases.Cases()[0]
	for _, key := range []struct {
		goal   *logic.Obligation
		format string
	}{
		{nil, native.Format}, {new(logic.Obligation), native.Format}, {tc.Goal, ""}, {tc.Goal, string(make([]byte, 256))},
	} {
		if hit, err := loadArtifact(dir, key.goal, key.format); !errors.Is(err, ErrInvalid) || hit != nil {
			t.Fatal(hit, err)
		}
		if err := saveArtifact(dir, key.goal, engine.Artifact{Format: key.format, Bytes: tc.Wire}); !errors.Is(err, ErrInvalid) {
			t.Fatal(err)
		}
	}
	data := make([]byte, maxArtifactBytes+1)
	for _, n := range []int{0, maxArtifactBytes + 1} {
		if err := saveArtifact(dir, tc.Goal, engine.Artifact{Format: native.Format, Bytes: data[:n]}); !errors.Is(err, ErrInvalid) {
			t.Fatal(err)
		}
	}
	a := engine.Artifact{Format: native.Format, Bytes: data[:maxArtifactBytes]}
	if err := saveArtifact(dir, tc.Goal, a); err != nil {
		t.Fatal(err)
	}
	if got, err := loadArtifact(dir, tc.Goal, native.Format); err != nil || got == nil || !bytes.Equal(got.Bytes, a.Bytes) {
		t.Fatal("lost maximum-size payload", err)
	}
}
