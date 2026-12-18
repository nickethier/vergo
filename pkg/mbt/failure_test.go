package mbt

import (
	"bytes"
	"os"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
)

func TestAutoSavePreservesPriorAnnotation(t *testing.T) {
	t.Chdir(t.TempDir())
	if err := os.WriteFile("go.mod", []byte("module test"), 0600); err != nil {
		t.Fatal(err)
	}
	raw := []byte(`{"#meta":{"vergo":{"test":"TestAutoSavePreservesPriorAnnotation","seed":"123"}},"states":[{"x":1}]}`)
	const path = "existing.itf.json"
	if err := os.WriteFile(path, raw, 0600); err != nil {
		t.Fatal(err)
	}
	tr, err := readTrace(path)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv(conformance.EnvTarget, "replay")
	cfg := Config[int]{autoSave: true}
	report := Report{Seed: "42"}
	if err := persistFailure(t, cfg, &report, TraceResult{}, tr, false); err != nil {
		t.Fatal(err)
	}
	saved, err := os.ReadFile(report.FailurePath)
	if err != nil || !bytes.Equal(saved, raw) {
		t.Fatalf("relabelled saved case: %s %v", saved, err)
	}
}
