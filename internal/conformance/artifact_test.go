package conformance

import (
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

func TestEmitAndReadDir(t *testing.T) {
	t.Setenv(EnvArtifactDir, "")
	if err := Emit(Artifact{Kind: "mbt", Test: "TestSkipped", Status: "conformance_passed"}); err != nil {
		t.Fatalf("Emit with unset env: %v", err)
	}

	dir := t.TempDir()
	t.Setenv(EnvArtifactDir, dir)
	want := Artifact{
		Version:      1,
		Kind:         "mbt",
		Test:         "TestLease/clean",
		Status:       "conformance_passed",
		Spec:         "verify/lease.qnt",
		SpecSHA256:   "abc",
		QuintVersion: "0.35.0",
		Seed:         "1",
		TracesRun:    50,
		PassedTraces: 50,
		Coverage:     []CoverageEntry{{Name: "expired", MinTraces: 5, ReachedTraces: 42, Passed: true}},
		DurationMS:   17,
	}
	if err := Emit(want); err != nil {
		t.Fatal(err)
	}
	got, err := ReadDir(dir)
	if err != nil || len(got) != 1 || !reflect.DeepEqual(got[0], want) {
		t.Fatalf("ReadDir = %+v, %v; want [%+v]", got, err, want)
	}

	if err := os.Symlink(filepath.Join(dir, "nope"), filepath.Join(dir, "bad.json")); err != nil {
		t.Fatal(err)
	}
	if _, err := ReadDir(dir); err == nil {
		t.Fatal("ReadDir accepted symlinked artifact")
	}
}
