package main

import (
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestStaleBuildAdvice(t *testing.T) {
	for _, tt := range []struct {
		built, active string
		stale         bool
	}{
		{"go1.26.12", "go1.27.5", true},
		{"go1.26.12", "go1.27.5 X:nocoverageredesign", true},
		{"go1.26rc1", "go1.27rc1", true},
		{"go1.27.0", "go1.27.5", false},
		{"go1.27.5", "go1.27.5", false},
		{"go1.27.5", "go1.26.12", false},
		{"devel go1.28-abcdef", "go1.27.5", false},
		{"go1.26.12", "", false},
	} {
		got := staleBuildAdvice(tt.built, tt.active)
		if (got != "") != tt.stale {
			t.Errorf("staleBuildAdvice(%q, %q) = %q", tt.built, tt.active, got)
		}
		if tt.stale && !strings.Contains(got, "GOTOOLCHAIN="+strings.Fields(tt.active)[0]+" go install ") {
			t.Errorf("advice lacks the rebuild command: %q", got)
		}
	}
}

// fakeGo puts a go command on PATH that reports a chosen GOVERSION.
func fakeGo(t *testing.T, script string) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("shell script")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go"), []byte("#!/bin/sh\n"+script+"\n"), 0755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir)
}

func TestExplainLoadFailure(t *testing.T) {
	load := moduleError("package_load_error", errors.New("unknown field rfd"))
	other := moduleError("invalid_arguments", errors.New("bad"))

	fakeGo(t, "echo go1.99.1")
	got := explainLoadFailure(load)
	var failure *moduleFailure
	if !errors.As(got, &failure) || failure.Code != "package_load_error" ||
		!strings.HasPrefix(failure.Message, "unknown field rfd\n") || !strings.Contains(failure.Message, "GOTOOLCHAIN=go1.99.1") {
		t.Fatalf("got %v", got)
	}
	if got := explainLoadFailure(other); got != other {
		t.Fatalf("changed an unrelated error: %v", got)
	}
	if explainLoadFailure(nil) != nil {
		t.Fatal("changed a nil error")
	}

	fakeGo(t, "echo "+strings.Fields(runtime.Version())[0])
	if got := explainLoadFailure(load); got != load {
		t.Fatalf("advice for a current build: %v", got)
	}
}
