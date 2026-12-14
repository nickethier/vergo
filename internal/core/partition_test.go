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
	"github.com/nickethier/vergo/internal/testenv"
)

type partitionCase struct {
	Xs          []uint64
	A, B, Pivot int
}

type partitionResult struct {
	Split              int
	AlreadyPartitioned bool
	Xs                 []uint64
}

func TestPartitionOrderedNativeReplay(t *testing.T) {
	selected := []struct {
		name string
		in   partitionCase
		want partitionResult
	}{
		{"singleton", partitionCase{[]uint64{9, 2, 8}, 1, 2, 1}, partitionResult{1, true, []uint64{9, 2, 8}}},
		{"already partitioned", partitionCase{[]uint64{4, 1, 3, 4, 5}, 0, 5, 0}, partitionResult{2, true, []uint64{3, 1, 4, 4, 5}}},
		{"offset minimum pivot", partitionCase{[]uint64{99, 4, 2, 5, 2, 7, 2, 88}, 1, 7, 4}, partitionResult{1, true, []uint64{99, 2, 2, 5, 4, 7, 2, 88}}},
		{"unsigned maximum pivot", partitionCase{[]uint64{9, 0, 1 << 63, math.MaxUint64, 8}, 1, 4, 3}, partitionResult{3, true, []uint64{9, 0, 1 << 63, math.MaxUint64, 8}}},
		{"single crossing swap", partitionCase{[]uint64{2, 3, 1}, 0, 3, 0}, partitionResult{1, false, []uint64{1, 2, 3}}},
		{"repeated crossing swaps", partitionCase{[]uint64{5, 9, 8, 7, 1, 2, 3}, 0, 7, 0}, partitionResult{3, false, []uint64{1, 3, 2, 5, 7, 8, 9}}},
	}
	var cases []partitionCase
	for _, tc := range selected {
		cases = append(cases, tc.in)
	}
	for _, xs := range sliceCorpus() {
		for a := range xs {
			for b := a + 1; b <= len(xs); b++ {
				for pivot := a; pivot < b; pivot++ {
					cases = append(cases, partitionCase{xs, a, b, pivot})
				}
			}
		}
	}
	native := nativePartition(t, cases)
	t.Logf("%d nonempty short window and pivot combinations", len(cases)-len(selected))
	var replay strings.Builder
	for i, tc := range selected {
		got := native[i]
		if got.Split != tc.want.Split || got.AlreadyPartitioned != tc.want.AlreadyPartitioned ||
			!slices.Equal(got.Xs, tc.want.Xs) {
			t.Fatalf("%s: native helper returned %+v, want %+v", tc.name, got, tc.want)
		}
		fmt.Fprintf(&replay, "example : implementation %s %d %d %d = some (%d, %t, %s) := by decide\n",
			insertionList(tc.in.Xs), tc.in.A, tc.in.B, tc.in.Pivot, got.Split, got.AlreadyPartitioned, insertionList(got.Xs))
	}

	t.Setenv("GOOS", "linux")
	for arch, width := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "partitionOrdered")
			if p.Bits != width || !p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64", "int", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"int", "bool", "[]uint64"}) {
				t.Fatalf("unexpected IR signature: %v -> %v (%d-bit, writable %t)", p.Inputs, p.Results, p.Bits, p.Writable)
			}
			for i, tc := range cases {
				original := slices.Clone(tc.Xs)
				got, err := core.Eval(p, []core.Value{
					{Slice: tc.Xs}, {Word: uint64(tc.A)}, {Word: uint64(tc.B)}, {Word: uint64(tc.Pivot)},
				})
				want := native[i]
				if err != nil || len(got) != 3 || got[0].Word != uint64(want.Split) ||
					got[1].Word != bitWord(want.AlreadyPartitioned) || !slices.Equal(got[2].Slice, want.Xs) {
					t.Fatalf("%v [%d,%d) pivot %d: IR returned %v, %v, native %+v",
						original, tc.A, tc.B, tc.Pivot, got, err, want)
				}
				if !slices.Equal(tc.Xs, original) {
					t.Fatalf("IR modified its input: got %v, want %v", tc.Xs, original)
				}
			}
			t.Run("Lean", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				model, err := core.Render(p, "partition")
				if err != nil {
					t.Fatal(err)
				}
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
					t.Fatalf("agreement or native replay failed: %v\n%.2000s", err, out)
				}
				checkPartitionFlagMutation(t, model, audit)
			})
		})
	}
}

func nativePartition(t *testing.T, cases []partitionCase) []partitionResult {
	t.Helper()
	const bridge = `package slices
func VergoPartition(xs []uint64, a, b, pivot int) (int, bool) {
	return partitionOrdered(xs, a, b, pivot)
}
`
	const runner = `package main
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
	results := make([]struct { Split int; AlreadyPartitioned bool; Xs []uint64 }, len(cases))
	for i, tc := range cases {
		results[i].Split, results[i].AlreadyPartitioned = slices.VergoPartition(tc.Xs, tc.A, tc.B, tc.Pivot)
		results[i].Xs = tc.Xs
	}
	if err := json.NewEncoder(os.Stdout).Encode(results); err != nil {
		panic(err)
	}
}
`
	return replayNativeSliceHelper[partitionResult](t, "partitionOrdered", bridge, runner, cases)
}

func checkPartitionFlagMutation(t *testing.T, model, audit string) {
	t.Helper()
	const before = "(.done j true "
	const after = "(.done j false "
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 || !strings.Contains(model[:cut], before) {
		t.Fatal("expected an executable terminal path with the already-partitioned flag set")
	}
	mutant := strings.ReplaceAll(model[:cut], before, after)
	const probe = `
example : implementation [9, 2, 8] 1 2 1 = some (1, false, [9, 2, 8]) := by decide
theorem checked : True := trivial
#print axioms checked
`
	if _, out, err := check.Run(mutant + probe); err != nil {
		t.Fatalf("mutant failed to type-check or return the changed flag: %v\n%.2000s", err, out)
	}
	if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
		t.Fatalf("expected Lean to reject the changed flag against the fixed quote: %v\n%.2000s", err, out)
	}
}

// Run one batch against an unexported helper in the host standard library.
func replayNativeSliceHelper[Result, Input any](t *testing.T, helper, bridgeSource, runnerSource string, cases []Input) []Result {
	t.Helper()
	return replayNativeSliceHelperOn[Result](t, runtime.GOOS, runtime.GOARCH, helper, bridgeSource, runnerSource, cases)
}

func replayNativeSliceHelperOn[Result, Input any](t *testing.T, osName, arch, helper, bridgeSource, runnerSource string, cases []Input) []Result {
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
	bridge := write("bridge.go", bridgeSource)
	virtual := filepath.Join(testenv.GOROOT(t), "src", "slices", "vergo_test_bridge.go")
	overlay, err := json.Marshal(map[string]map[string]string{"Replace": {virtual: bridge}})
	if err != nil {
		t.Fatal(err)
	}
	main := write("main.go", runnerSource)
	input, err := json.Marshal(cases)
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "-overlay", write("overlay.json", string(overlay)), main)
	cmd.Env = append(os.Environ(), "GOARCH="+arch, "GOOS="+osName, "GOWORK=off")
	cmd.Stdin = bytes.NewReader(input)
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native %s helper: %v\n%s", helper, err, raw)
	}
	var results []Result
	if err := json.Unmarshal(raw, &results); err != nil || len(results) != len(cases) {
		t.Fatalf("native %s results: got %d rows, want %d: %v", helper, len(results), len(cases), err)
	}
	return results
}
