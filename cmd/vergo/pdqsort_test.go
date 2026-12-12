package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
)

func TestPdqSortCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	flags := []string{"-profile", "mutable", "-spec", "pdqsort", "-pkg", "slices", "-func", "pdqsortOrdered"}
	proofFlags := []string{"less=../../examples/ordered/Less.proof"}
	for spec, name := range map[string]string{
		"insertion": "InsertionSort", "heap-sort": "HeapSort", "sift-down": "SiftDown", "break-patterns": "BreakPatterns", "choose-pivot": "ChoosePivot", "reverse-range": "ReverseRange", "partial-insertion": "PartialInsertion", "partition-equal": "PartitionEqual", "partition": "Partition",
	} {
		proofFlags = append(proofFlags, spec+"=../../examples/slices/"+name+".proof")
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for action, status := range map[string]string{"validate": "translation_validated", "obligations": "obligations_generated"} {
				var b bytes.Buffer
				if err := run(append([]string{action}, flags...), &b); err != nil {
					t.Fatalf("%s: %v\n%.4500s", action, err, b.String())
				}
				var report struct {
					Status  string
					Modules map[string]string
				}
				if err := json.Unmarshal(b.Bytes(), &report); err != nil || report.Status != status {
					t.Fatalf("%s: %v, status %q", action, err, report.Status)
				}
				if action == "obligations" && (!strings.Contains(report.Modules["Audit"], ".Proof.proved") || !strings.Contains(report.Modules["Contract"], "2 * xs.length < Target.intLimit")) {
					t.Fatal("missing helper audit or pdqsort precondition")
				}
			}
			p, err := core.Load(".", "slices", "pdqsortOrdered")
			if err != nil {
				t.Fatal(err)
			}
			model, err := core.Render(p, "pdqsort")
			if err != nil {
				t.Fatal(err)
			}
			deps, err := helpersFor("pdqsort", p, evidence.Manifest{}, false)
			if err != nil {
				t.Fatal(err)
			}
			a := request{action: "emit", profile: "mutable", spec: "pdqsort", helpers: proofFlags}
			ms, err := a.bind(p, model, "pdqsort", deps, map[string]any{})
			if err != nil {
				t.Fatal(err)
			}
			var imports strings.Builder
			var namespaces []string
			for i, d := range deps {
				fmt.Fprintf(&imports, "import %s\n", helperModuleName(i))
				namespaces = append(namespaces, d.ns)
			}
			ms = append(ms, auditStatements(false, imports.String(), namespaces, agreementPaths(p)...))
			if _, out, err := check.RunModules(ms); err != nil {
				t.Fatalf("helper proof graph: %v\n%.4500s", err, out)
			}
		})
	}
}
