package main

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"strings"
	"testing"
)

func TestLowerBound(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	const example = "../../examples/search"
	const mutants = "../../internal/core/testdata/search"
	for _, tc := range []struct {
		pkg, fn, arch, status string
		bits                  int
	}{
		{example, "LowerBound", "amd64", "model_proved", 64},
		{example, "LowerBound", "386", "model_proved", 32},
		{mutants, "UpperBound", "amd64", "unknown", 64},
		{mutants, "Stalled", "amd64", "unknown", 64},
		{mutants, "Writes", "amd64", "unsupported", 0},
	} {
		t.Run(tc.fn+tc.arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", tc.arch)
			args := []string{"check", "-profile", "lower-bound", "-pkg", tc.pkg, "-func", tc.fn, "-proof", example + "/LowerBound.proof"}
			var buf bytes.Buffer
			err := run(args, &buf)
			var r struct {
				Status, Diagnostics string
				Bits                int    `json:"int_bits"`
				Contract            string `json:"contract_sha256"`
			}
			if e := json.Unmarshal(buf.Bytes(), &r); e != nil || r.Status != tc.status || r.Bits != tc.bits || (err == nil) != (tc.status == "model_proved") {
				t.Fatalf("%v %v %s", e, err, buf.String())
			}
			if tc.bits != 0 && (len(r.Contract) != 64 || r.Diagnostics == "") {
				t.Fatalf("missing verification evidence %s", buf.String())
			}
			if tc.status == "unknown" && !strings.Contains(r.Diagnostics, "error:") {
				t.Fatalf("expected Lean proof rejection %s", buf.String())
			}
		})
	}
}

func TestLowerBoundProfile(t *testing.T) {
	base := []string{"-profile", "lower-bound", "-pkg", "../../examples/search", "-func", "LowerBound"}
	for _, action := range []string{"emit", "extract"} {
		var buf bytes.Buffer
		if err := run(append([]string{action}, base...), &buf); err != nil {
			t.Fatal(err)
		}
		if action == "emit" && !strings.Contains(buf.String(), "def LowerBoundSpec : Prop") {
			t.Fatal("missing built-in contract")
		}
		if action == "extract" && !json.Valid(buf.Bytes()) {
			t.Fatal("invalid IR")
		}
	}
	for _, a := range [][]string{{"check", "-contract", "unrelated.json", "-proof", "other"}, {"check"}, {"witness", "-input", "1"}} {
		var buf bytes.Buffer
		if run(append(a, base...), &buf) == nil {
			t.Fatal("accepted invalid arguments", a)
		}
	}
}
