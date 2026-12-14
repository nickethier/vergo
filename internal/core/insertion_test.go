package core_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testenv"
)

func TestInsertionSortOrderedEval(t *testing.T) {
	inputs := append(sliceCorpus(),
		[]uint64{99, 7, 6, 5, 4, 3, 2, 1, 88},
		[]uint64{0, math.MaxUint64, 3, 3, 1 << 63, 0, 5},
	)
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "insertionSortOrdered")
			if !p.Writable || !slices.Equal(p.Slots, []string{"bool", "int", "int", "[]uint64"}) ||
				!slices.Equal(p.Inputs, []string{"[]uint64", "int", "int"}) ||
				!slices.Equal(p.Results, []string{"[]uint64"}) {
				t.Fatalf("unexpected insertion sort IR: %+v", p)
			}
			for _, input := range inputs {
				original := slices.Clone(input)
				for a := 0; a <= len(input); a++ {
					for b := a; b <= len(input); b++ {
						want := slices.Clone(original)
						slices.Sort(want[a:b])
						got, err := core.Eval(p, insertionArgs(input, a, b))
						if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, want) ||
							(got[0].Slice == nil) != (want == nil) {
							t.Fatalf("insertionSortOrdered(%v, %d, %d) = %v, %v, want %v", original, a, b, got, err, want)
						}
						if len(got[0].Slice) > 0 {
							got[0].Slice[0]++
						}
						if !slices.Equal(input, original) {
							t.Fatalf("input mutated for [%d:%d]: got %v, want %v", a, b, input, original)
						}
					}
				}
			}
			// Once j reaches zero the && must guard the read of data[j-1].
			args := insertionArgs([]uint64{2, 1}, 0, 2)
			if got, err := core.Eval(p, args); err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, []uint64{1, 2}) {
				t.Fatalf("short-circuited comparison: got %v, %v", got, err)
			}
			if got, err := core.EvalFuel(p, args, 1); got != nil || !errors.Is(err, core.ErrFuel) {
				t.Fatalf("insufficient fuel: got %v, %v", got, err)
			}
		})
	}
}

func insertionArgs(xs []uint64, a, b int) []core.Value {
	return []core.Value{{Slice: xs}, {Word: uint64(a)}, {Word: uint64(b)}}
}

func insertionList(xs []uint64) string {
	elements := make([]string, len(xs))
	for i, x := range xs {
		elements[i] = strconv.FormatUint(x, 10)
	}
	return "[" + strings.Join(elements, ", ") + "]"
}

type insertionCase struct {
	Xs []uint64
	A  int
	B  int
}

// Expose the same unexported standard library helper for native replay.
// Extraction still reads the unmodified package.
func nativeInsertion(t *testing.T, cases []insertionCase) [][]uint64 {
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
func VergoInsertion(xs []uint64, a, b int) { insertionSortOrdered(xs, a, b) }
`)
	virtual := filepath.Join(testenv.GOROOT(t), "src", "slices", "vergo_insertion_test_bridge.go")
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
	var cases []struct { Xs []uint64; A, B int }
	if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil {
		panic(err)
	}
	results := make([][]uint64, len(cases))
	for i, tc := range cases {
		slices.VergoInsertion(tc.Xs, tc.A, tc.B)
		results[i] = tc.Xs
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
		t.Fatalf("native insertion helper: %v\n%s", err, raw)
	}
	var results [][]uint64
	if err := json.Unmarshal(raw, &results); err != nil || len(results) != len(cases) {
		t.Fatalf("native insertion results: got %d rows, want %d: %v", len(results), len(cases), err)
	}
	return results
}

func TestInsertionSortOrderedLean(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	inputs := []insertionCase{
		{nil, 0, 0},
		{[]uint64{2, 1}, 0, 2},
		{[]uint64{99, 7, 6, 5, 4, 3, 2, 1, 88}, 1, 8},
		{[]uint64{0, math.MaxUint64, 3, 3, 1 << 63, 0, 5}, 0, 7},
		{[]uint64{3, 2, 1}, 2, 3},
		{[]uint64{3, 2, 1}, 3, 3},
	}
	var cases strings.Builder
	for i, got := range nativeInsertion(t, inputs) {
		tc := inputs[i]
		fmt.Fprintf(&cases, "example : implementation %s %d %d = some %s := by decide\n",
			insertionList(tc.Xs), tc.A, tc.B, insertionList(got))
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			model, err := core.Render(evalLoad(t, ".", "slices", "insertionSortOrdered"), "insertion")
			if err != nil {
				t.Fatal(err)
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + cases.String() + audit); err != nil {
				t.Fatalf("agreement or native replay failed: %v\n%.1500s", err, out)
			}
			if arch == "amd64" {
				checkInsertionHeaderMutation(t, model, audit)
			}
		})
	}
}

// Redirect the outer-to-inner transfer while leaving the quoted SSA fixed.
func checkInsertionHeaderMutation(t *testing.T, model, audit string) {
	t.Helper()
	const before = "(.next true i i mem)"
	const after = "(.next false i i mem)"
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 || strings.Count(model[:cut], before) != 1 {
		t.Fatalf("expected one executable outer-to-inner transfer %q", before)
	}
	mutant := strings.Replace(model[:cut], before, after, 1)
	const probe = `
example : step [2, 1] 0 2 false 1 1 [2, 1] = .next false 1 1 [2, 1] := by decide
theorem checked : True := trivial
#print axioms checked
`
	if _, out, err := check.Run(mutant + probe); err != nil {
		t.Fatalf("mutant failed to type-check or branch to the outer header: %v\n%.1500s", err, out)
	}
	if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
		t.Fatalf("expected Lean to reject changed header transfer: %v\n%.1500s", err, out)
	}
}
