//go:build stdlib

package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"path/filepath"
	"testing"
)

// Use the same property and proof as the standalone conformance target.
func TestStdlibStringPrefix(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	dir := filepath.Join("..", "..", "testdata", "conformance", "m15_strings", "verify")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			var buf bytes.Buffer
			err := run([]string{"check", "-profile", "auto", "-pkg", "internal/stringslite", "-func", "HasPrefix", "-contract", filepath.Join(dir, "Prefix.lean"), "-proof", filepath.Join(dir, "PrefixProof.lean")}, &buf)
			var got report
			if err != nil || json.Unmarshal(buf.Bytes(), &got) != nil || got.Status != "model_proved" || got.Translation != "ir_model_agreement" || len(got.Certificate) != 64 {
				t.Fatalf("HasPrefix: %v\n%.1600s", err, buf.String())
			}
		})
	}
}

func TestStdlibCuts(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	dir := "../../examples/strings/"
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, name := range []string{"CutPrefix", "CutSuffix"} {
				r := replayCheck(t, "model_proved", "-profile", "auto", "-pkg", "strings", "-func", name, "-contract", dir+name+".lean", "-proof", dir+name+"Proof.lean")
				if r.Translation != "ir_model_agreement" || len(r.Certificate) != 64 {
					t.Fatal(name, r)
				}
			}
		})
	}
}
