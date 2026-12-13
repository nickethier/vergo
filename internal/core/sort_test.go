package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestSortNativeReplay(t *testing.T) {
	pattern := func(n int, value func(int) uint64) []uint64 {
		xs := make([]uint64, n)
		for i := range xs {
			xs[i] = value(i)
		}
		return xs
	}
	cases := [][]uint64{
		{}, {1}, {math.MaxUint64, 0},
		{math.MaxUint64, 1, 1 << 63, 0, 1, 1 << 63, 0},
		pattern(56, func(i int) uint64 { return uint64(56 - i) }), // decreasing pivot hint
		pattern(64, func(i int) uint64 {
			if i == 14 || i == 15 {
				return uint64(i ^ 1)
			}
			return uint64(i)
		}),
		pattern(45, func(i int) uint64 { return uint64(i % 3) }), // equal partition
		pattern(96, func(i int) uint64 { return uint64(i % 7) }), // sawtooth
		// Repeated imbalanced partitions exhaust the limit computed by bits.Len
		// and reach heapSortOrdered on both Go 1.26.12 targets.
		{33, 31, 14, 38, 48, 41, 32, 36, 13, 34, 37, 1, 2, 46, 35, 44, 6,
			43, 8, 7, 10, 12, 45, 3, 4, 42, 39, 47, 25, 9, 11, 40, 15, 50, 17,
			5, 0, 30, 29, 28, 27, 26, 16, 24, 23, 22, 21, 20, 19, 18},
	}
	const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "Sort")
			if !p.Writable || p.Step != nil || len(p.Slots) != 0 || len(p.Callees) != 2 ||
				p.Callees[0].Package != "math/bits" || p.Callees[0].Function != "Len" ||
				len(p.Callees[0].Callees) != 2 || p.Callees[0].Callees[0].Function != "Len32" || p.Callees[0].Callees[1].Function != "Len64" ||
				p.Callees[1].Function != "pdqsortOrdered" || !p.Callees[1].Recursive {
				t.Fatalf("unexpected Sort IR: %+v", p)
			}
			native := nativeSort(t, cases)
			var replay strings.Builder
			for i, xs := range cases {
				orig := slices.Clone(xs)
				got, err := core.Eval(p, []core.Value{{Slice: xs}})
				if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, native[i]) || !slices.Equal(orig, xs) {
					t.Fatalf("case %d: IR %v, %v; native %v", i, got, err, native[i])
				}
				fmt.Fprintf(&replay, "example : implementation %s = some %s := by native_decide\n", insertionList(xs), insertionList(native[i]))
			}
			model, err := core.Render(p, "sort")
			if err != nil {
				t.Fatal(err)
			}
			// Agreement alone uses this subset of the public proof's approved axioms.
			const axioms = "'checked' depends on axioms: [propext, Quot.sound]"
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required for agreement replay")
			}
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil || !slices.Contains(strings.Split(out, "\n"), axioms) {
				t.Fatalf("unexpected agreement audit: %v\n%.4000s", err, out)
			}
			// Mutate only Sort's executable call site, leaving all quoted code and callees fixed.
			start := strings.LastIndex(model, "\ndef implementation (xs : List Nat)")
			end := strings.LastIndex(model, "\n-- Agreement certificate")
			if start < 0 || end <= start {
				t.Fatal("missing Sort implementation or certificate")
			}
			executable := model[start:end]
			mutant := strings.Replace(executable, "Callee1.implementation xs 0", "Callee1.implementation xs 1", 1)
			if mutant == executable {
				t.Fatal("missing Sort call site")
			}
			if _, out, err := check.Run(model[:start] + mutant + model[end:] + audit); err == nil || !strings.Contains(out, "error: unsolved goals") {
				t.Fatalf("executable mutant: %v\n%.4000s", err, out)
			}
		})
	}
}

func nativeSort(t *testing.T, cases [][]uint64) [][]uint64 {
	t.Helper()
	const source = `package main
import ("encoding/json"; "os"; "slices")
func main() {
 var cases [][]uint64
 if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
 for _, xs := range cases { slices.Sort(xs) }
 if err := json.NewEncoder(os.Stdout).Encode(cases); err != nil { panic(err) }
}
`
	path := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	input, err := json.Marshal(cases)
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", path)
	cmd.Stdin = bytes.NewReader(input)
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native Sort: %v\n%s", err, raw)
	}
	var results [][]uint64
	if err := json.Unmarshal(raw, &results); err != nil || len(results) != len(cases) {
		t.Fatalf("native Sort results: got %d rows, want %d: %v", len(results), len(cases), err)
	}
	return results
}
