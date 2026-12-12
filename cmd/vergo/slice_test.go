package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

func TestSliceEvidence(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct{ action, profile, pkg, name, arch string }{
		{"check", "slice-index", "slices", "Index", "386"},
		{"check", "slice-index", "slices", "Index", "amd64"},
		{"validate", "slice-index", "slices", "Index", "amd64"},
		{"validate", "lower-bound", "../../examples/search", "LowerBound", "amd64"},
	} {
		t.Run(tc.action+tc.name+tc.arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", tc.arch)
			args := []string{tc.action, "-profile", tc.profile, "-pkg", tc.pkg, "-func", tc.name}
			want := "translation_validated"
			if tc.action == "check" {
				args = append(args, "-proof", "../../examples/slices/Index.proof")
				want = "model_proved"
			}
			var b bytes.Buffer
			err := run(args, &b)
			var r struct {
				Status, Translation, Diagnostics string
				Cert                             string `json:"certificate_sha256"`
				Bits                             int    `json:"int_bits"`
			}
			bits := 64
			if tc.arch == "386" {
				bits = 32
			}
			if json.Unmarshal(b.Bytes(), &r) != nil || err != nil || r.Status != want || r.Bits != bits || len(r.Cert) != 64 || r.Translation != "slice_ir_model_agreement" {
				t.Fatalf("%v %+v", err, r)
			}
		})
	}
	if run([]string{"validate", "-profile", "lower-bound", "-pkg", "../../examples/search", "-func", "LowerBoundHelper"}, &bytes.Buffer{}) == nil {
		t.Fatal("claimed agreement across a helper")
	}
}

func TestSliceMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	var buf bytes.Buffer
	if err := run([]string{"emit", "-profile", "slice-index", "-pkg", "slices", "-func", "Index"}, &buf); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{{"lo < xs.length", "lo ≤ xs.length"}, {"(lo + 1) < indexLimit", "(lo + 1) ≤ indexLimit"}, {"then -1 else", "then 0 else"}} {
		src := strings.Replace(buf.String(), change[0], change[1], 1)
		if src == buf.String() {
			t.Fatal("mutation missed", change)
		}
		_, out, err := check.Run(src + "\ntheorem checked : IndexAgreement := index_validated\n#print axioms checked\n")
		if err == nil || !strings.Contains(out, "error:") {
			t.Fatal("expected rejected certificate", change, out)
		}
	}
}
