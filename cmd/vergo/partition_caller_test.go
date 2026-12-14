//go:build stdlib

package main

import (
	"os"
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
)

// A downstream theorem exercises the helper summary without claiming to
// verify the body of pdqsortOrdered. Use the same project as the CLI.
func TestPartitionCaller(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Run("equal", func(t *testing.T) {
		checkPartitionCaller(t, "partition-equal", "partitionEqualOrdered", partitionEqualProof, "PartitionCaller.lean")
	})
	t.Run("ordinary", func(t *testing.T) {
		checkPartitionCaller(t, "partition", "partitionOrdered", partitionProof, "OrdinaryCaller.lean")
	})
}

func checkPartitionCaller(t *testing.T, kind, fn, proof, audit string) {
	downstream, err := os.ReadFile("../../research/m4/" + audit)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p, err := core.Load(".", "slices", fn)
			if err != nil {
				t.Fatal(err)
			}

			model, err := core.Render(p, kind)
			if err != nil {
				t.Fatal(err)
			}
			dep, err := helpersFor(kind, p, evidence.Manifest{}, false)
			if err != nil {
				t.Fatal(err)
			}
			a := request{action: "check", profile: "mutable", spec: kind, proof: proof, helpers: []string{partitionHelperProof}}
			ms, err := a.bind(p, model, kind, dep, map[string]any{}, agreementPaths(p))
			if err != nil {
				t.Fatal(err)
			}
			ms[len(ms)-1] = check.Module{Name: "Audit", Source: string(downstream)}
			if _, out, err := check.RunModules(ms); err != nil {
				t.Fatalf("%v\n%.1200s", err, out)
			}
		})
	}
}
