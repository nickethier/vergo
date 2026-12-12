package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestSortCLI(t *testing.T) {
	flags := []string{"-profile", "mutable", "-spec", "sort", "-pkg", "slices", "-func", "Sort"}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, tc := range []struct{ action, status string }{
				{"validate", "translation_validated"},
				{"obligations", "obligations_generated"},
			} {
				var b bytes.Buffer
				if err := run(append([]string{tc.action}, flags...), &b); err != nil {
					t.Fatalf("%s: %v\n%.4500s", tc.action, err, b.String())
				}
				var report struct {
					Status  string
					Modules map[string]string
				}
				if err := json.Unmarshal(b.Bytes(), &report); err != nil || report.Status != tc.status {
					t.Fatalf("%s: %v, status %q", tc.action, err, report.Status)
				}
				if tc.action != "obligations" {
					continue
				}
				for _, want := range []string{"Callee1.Proof.proved", "Callee1.Callee", "Callee0.validated", "Callee0.Callee0.validated"} {
					if !strings.Contains(report.Modules["Audit"], want) {
						t.Errorf("missing audit entry %s", want)
					}
				}
				if !strings.Contains(report.Modules["Contract"], "2 * xs.length < Target.intLimit") {
					t.Error("missing public Sort precondition")
				}
			}
		})
	}
}
