package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

type partitionEqualCase struct {
	name        string
	Xs          []uint64
	A, B, Pivot int
	want        partitionEqualResult
}

type partitionEqualResult struct {
	Split int
	Xs    []uint64
}

func TestPartitionEqualOrderedNativeReplay(t *testing.T) {
	cases := []partitionEqualCase{
		{"duplicates", []uint64{2, 8, 2, 5, 2, 7}, 0, 6, 0, partitionEqualResult{3, []uint64{2, 2, 2, 5, 8, 7}}},
		{"all equal", []uint64{4, 4, 4, 4}, 0, 4, 2, partitionEqualResult{4, []uint64{4, 4, 4, 4}}},
		{"minimum pivot at end", []uint64{math.MaxUint64, 1 << 63, 0}, 0, 3, 2, partitionEqualResult{1, []uint64{0, 1 << 63, math.MaxUint64}}},
		{"offset with swaps", []uint64{99, 4, 2, 5, 2, 7, 2, 88}, 1, 7, 4, partitionEqualResult{4, []uint64{99, 2, 2, 2, 4, 7, 5, 88}}},
		{"singleton window", []uint64{9, 2, 8}, 1, 2, 1, partitionEqualResult{2, []uint64{9, 2, 8}}},
		// The algorithm still runs when the pivot is not minimal. Here it
		// groups 1 with 3, which violates the equal-region postcondition.
		{"non-minimum pivot", []uint64{8, 3, 1, 4, 9}, 1, 4, 1, partitionEqualResult{3, []uint64{8, 3, 1, 4, 9}}},
	}
	native := nativePartitionEqual(t, cases)
	var replay strings.Builder
	for i, tc := range cases {
		got := native[i]
		if got.Split != tc.want.Split || !slices.Equal(got.Xs, tc.want.Xs) {
			t.Fatalf("%s: native helper returned %+v, want %+v", tc.name, got, tc.want)
		}
		fmt.Fprintf(&replay, "example : implementation %s %d %d %d = some (%d, %s) := by decide\n",
			insertionList(tc.Xs), tc.A, tc.B, tc.Pivot, got.Split, insertionList(got.Xs))
	}

	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "partitionEqualOrdered")
			if !p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64", "int", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"int", "[]uint64"}) {
				t.Fatalf("unexpected partitionEqualOrdered IR signature: %+v", p)
			}
			for i, tc := range cases {
				original := slices.Clone(tc.Xs)
				got, err := core.Eval(p, []core.Value{
					{Slice: tc.Xs}, {Word: uint64(tc.A)}, {Word: uint64(tc.B)}, {Word: uint64(tc.Pivot)},
				})
				want := native[i]
				if err != nil || len(got) != 2 || int64(got[0].Word) != int64(want.Split) ||
					!slices.Equal(got[1].Slice, want.Xs) {
					t.Fatalf("%s: IR returned %v, %v, want %+v", tc.name, got, err, want)
				}
				if !slices.Equal(tc.Xs, original) {
					t.Fatalf("%s: IR modified its input: got %v, want %v", tc.name, tc.Xs, original)
				}
			}
			t.Run("Lean", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				model, err := core.Render(p, "partition-equal")
				if err != nil {
					t.Fatal(err)
				}
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
					t.Fatalf("agreement or native replay failed: %v\n%.2000s", err, out)
				}
				checkPartitionEqualSplitMutation(t, model, audit)
			})
		})
	}
}

func checkPartitionEqualSplitMutation(t *testing.T, model, audit string) {
	t.Helper()
	const before = "(.done i mem)"
	const after = "(.done (i + 1) mem)"
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 || strings.Count(model[:cut], before) != 2 {
		t.Fatalf("expected both executable terminal paths to return the split and memory")
	}
	mutant := strings.ReplaceAll(model[:cut], before, after)
	const probe = `
example : implementation [9, 2, 8] 1 2 1 = some (3, [9, 2, 8]) := by decide
theorem checked : True := trivial
#print axioms checked
`
	if _, out, err := check.Run(mutant + probe); err != nil {
		t.Fatalf("mutant failed to type-check or return the changed split: %v\n%.2000s", err, out)
	}
	if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
		t.Fatalf("expected Lean to reject the changed split against the fixed quote: %v\n%.2000s", err, out)
	}
}

// The overlay exposes the unexported helper only for native replay.
func nativePartitionEqual(t *testing.T, cases []partitionEqualCase) []partitionEqualResult {
	t.Helper()
	dir := t.TempDir()
	write := func(name, source string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	bridge := write("bridge.go", `package slices
func VergoPartitionEqual(xs []uint64, a, b, pivot int) int {
	return partitionEqualOrdered(xs, a, b, pivot)
}
`)
	virtual := filepath.Join(runtime.GOROOT(), "src", "slices", "vergo_partition_equal_test_bridge.go")
	overlay, err := json.Marshal(map[string]map[string]string{"Replace": {virtual: bridge}})
	if err != nil {
		t.Fatal(err)
	}
	main := write("main.go", `package main
import (
	"encoding/json"
	"os"
	"slices"
)
func main() {
	var cases []struct { Xs []uint64; A, B, Pivot int }
	if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil {
		panic(err)
	}
	results := make([]struct { Split int; Xs []uint64 }, len(cases))
	for i, tc := range cases {
		results[i].Split = slices.VergoPartitionEqual(tc.Xs, tc.A, tc.B, tc.Pivot)
		results[i].Xs = tc.Xs
	}
	if err := json.NewEncoder(os.Stdout).Encode(results); err != nil {
		panic(err)
	}
}
`)
	input, err := json.Marshal(cases)
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "-overlay", write("overlay.json", string(overlay)), main)
	cmd.Env = append(os.Environ(), "GOARCH="+runtime.GOARCH, "GOOS="+runtime.GOOS, "GOWORK=off")
	cmd.Stdin = bytes.NewReader(input)
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native partitionEqualOrdered helper: %v\n%s", err, raw)
	}
	var results []partitionEqualResult
	if err := json.Unmarshal(raw, &results); err != nil || len(results) != len(cases) {
		t.Fatalf("native partitionEqualOrdered results: got %d rows, want %d: %v", len(results), len(cases), err)
	}
	return results
}

// Compare even non-minimum pivots, where the contract gives no guarantee.
// Batch all windows in one native process to avoid per-case compilation.
func TestPartitionEqualShortWindows(t *testing.T) {
	var cases []partitionEqualCase
	for _, xs := range sliceCorpus() {
		for lo := range xs {
			for hi := lo + 1; hi <= len(xs); hi++ {
				for pivot := lo; pivot < hi; pivot++ {
					cases = append(cases, partitionEqualCase{Xs: xs, A: lo, B: hi, Pivot: pivot})
				}
			}
		}
	}
	native := nativePartitionEqual(t, cases)
	t.Logf("%d nonempty window and pivot combinations", len(cases))
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "partitionEqualOrdered")
			for i, tc := range cases {
				got, err := core.Eval(p, []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.A)}, {Word: uint64(tc.B)}, {Word: uint64(tc.Pivot)}})
				want := native[i]
				if err != nil || len(got) != 2 || got[0].Word != uint64(want.Split) || !slices.Equal(got[1].Slice, want.Xs) {
					t.Fatalf("%v [%d,%d) pivot %d: IR returned %v, %v, native %+v", tc.Xs, tc.A, tc.B, tc.Pivot, got, err, want)
				}
			}
		})
	}
}
