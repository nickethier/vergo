package conform

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/testutil"
)

func heapIntegrationFixture(t *testing.T, dir, fn string) (Plan, *core.Program) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOWORK", "off")
	p, err := core.Load(dir, ".", fn)
	if err != nil {
		t.Fatal(err)
	}
	target := manifest.Target{Name: "heap", Package: ".", Func: fn}
	plan, err := NewHeapPlan(target, runtime.GOOS+"/"+runtime.GOARCH, p)
	if err != nil {
		t.Fatal(err)
	}
	return plan, p
}

func checkHeapBatch(t *testing.T, dir string, plan Plan, p *core.Program, cases []HeapCase, want []HeapObservation) {
	t.Helper()
	rows, digest, err := RunHeap(t.Context(), dir, plan, p, cases, nil)
	if err != nil || len(rows) != len(cases) {
		t.Fatalf("got %d of %d records: %v", len(rows), len(cases), err)
	}
	artifact := HeapArtifact{Kind: "heap", Version: Version, Plan: plan, Records: rows, Evidence: Evidence{Model: digest}}
	data, err := json.Marshal(artifact)
	if err != nil {
		t.Fatal(err)
	}
	saved, err := DecodeHeapArtifact(data)
	if err != nil {
		t.Fatal(err)
	}
	if err := saved.Validate(p); err != nil {
		t.Fatal(err)
	}
	if len(saved.Records) != len(rows) || saved.Evidence.Model != digest {
		t.Fatal("lost heap records or model digest")
	}
	for i, r := range saved.Records {
		got, w := r.Go, want[i]
		if !r.Match() || r.Case.ID != cases[i].ID || got.ID != cases[i].ID ||
			!slices.Equal(got.Results, w.Results) || !slices.EqualFunc(got.Post, w.Post, slices.Equal[[]string]) ||
			!reflect.DeepEqual(got.Window, w.Window) || !slices.Equal(got.Cells, w.Cells) {
			t.Fatalf("%s: got %+v, want %+v", cases[i].ID, r, w)
		}
	}
}

func TestHeapUpdateIntegration(t *testing.T) {
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/conformance/m16_memory")); err != nil {
		t.Fatal(err)
	}
	plan, p := heapIntegrationFixture(t, dir, "Update")
	cases := []HeapCase{
		{ID: "alias", Objects: [][]string{{"7", "9"}}, Roots: []int{1, 1}, Args: []string{"3"}},
		{ID: "distinct", Objects: [][]string{{"7", "9"}, {"7", "9"}}, Roots: []int{1, 2}, Args: []string{"3"}},
		{ID: "nil", Objects: [][]string{{"7", "9"}}, Roots: []int{0, 1}, Args: []string{"3"}},
	}
	want := []HeapObservation{
		{Results: []string{"true", "11"}, Post: [][]string{{"11", "9"}, {"11", "9"}}},
		{Results: []string{"false", "10"}, Post: [][]string{{"10", "9"}, {"8", "9"}}},
		{Results: []string{"false", "0"}, Post: [][]string{{"0", "0"}, {"7", "9"}}},
	}
	checkHeapBatch(t, dir, plan, p, cases, want)

	// Keep the loaded model fixed. With distinct roots the second write
	// affects only the post-state, so a result-only comparator would pass.
	path := filepath.Join(dir, "probes.go")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(strings.Replace(string(src), "b.N++", "b.N += 2", 1)), 0600); err != nil {
		t.Fatal(err)
	}
	rows, _, err := RunHeap(t.Context(), dir, plan, p, cases[1:2], nil)
	if err != nil || len(rows) != 1 {
		t.Fatalf("mutation run: %+v, %v", rows, err)
	}
	r := rows[0]
	if r.Match() || !slices.Equal(r.Go.Results, want[1].Results) || !slices.Equal(r.Lean.Results, r.Go.Results) ||
		!reflect.DeepEqual(r.Lean.Post, want[1].Post) || !reflect.DeepEqual(r.Go.Post, [][]string{{"10", "9"}, {"9", "9"}}) {
		t.Fatalf("expected only the second root to diverge: %+v", r)
	}
}

func TestHeapWindowIntegration(t *testing.T) {
	dir := t.TempDir()
	for name, src := range map[string]string{
		"go.mod":     testutil.GoMod("example.org/windows"),
		"windows.go": "package windows\nfunc Tail(x []uint64, y ...uint64) []uint64 { return y[1:] }\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	plan, p := heapIntegrationFixture(t, dir, "Tail")
	// Equal contents cannot identify which backing object Tail returned.
	cases := []HeapCase{
		{ID: "shared", Objects: [][]string{{"4", "5", "6", "7", "8"}}, Windows: []WindowRef{{1, 0, 3, 5}, {1, 1, 2, 3}}},
		{ID: "distinct", Objects: [][]string{{"4", "5", "6", "7", "8"}, {"4", "5", "6", "7", "8"}}, Windows: []WindowRef{{1, 0, 3, 5}, {2, 1, 2, 3}}},
	}
	checkHeapBatch(t, dir, plan, p, cases, []HeapObservation{
		{Window: &WindowRef{1, 2, 1, 2}, Cells: []string{"6", "7"}, Post: [][]string{{"4", "5", "6", "7", "8"}}},
		{Window: &WindowRef{2, 2, 1, 2}, Cells: []string{"6", "7"}, Post: [][]string{{"4", "5", "6", "7", "8"}, {"4", "5", "6", "7", "8"}}},
	})

	// Returning the same range from x instead of y changes only the
	// backing identity in the distinct case. Shared roots still agree.
	const mutant = "package windows\nfunc Tail(x []uint64, y ...uint64) []uint64 { return x[2:3:4] }\n"
	if err := os.WriteFile(filepath.Join(dir, "windows.go"), []byte(mutant), 0600); err != nil {
		t.Fatal(err)
	}
	rows, _, err := RunHeap(t.Context(), dir, plan, p, cases, nil)
	if err != nil || len(rows) != 2 || !rows[0].Match() || rows[1].Match() {
		t.Fatalf("expected a mismatch only for distinct roots: %+v, %v", rows, err)
	}
	r := rows[1]
	if !reflect.DeepEqual(r.Lean.Window, &WindowRef{2, 2, 1, 2}) || !reflect.DeepEqual(r.Go.Window, &WindowRef{1, 2, 1, 2}) ||
		!slices.Equal(r.Lean.Cells, r.Go.Cells) || !reflect.DeepEqual(r.Lean.Post, r.Go.Post) {
		t.Fatalf("expected only backing identity to diverge: %+v", r)
	}
}

func TestHeapAppendIntegration(t *testing.T) {
	const dir = "../../testdata/conformance/m35_alias"
	plan, p := heapIntegrationFixture(t, dir, "Watch")
	// The observer shares the original private allocation. Appending one
	// element fits, but two elements detach the destination.
	checkHeapBatch(t, dir, plan, p, []HeapCase{
		{ID: "reuse", Objects: [][]string{{"7", "8"}}, Windows: []WindowRef{{1, 0, 1, 2}}},
		{ID: "grow", Objects: [][]string{{"7", "8"}}, Windows: []WindowRef{{1, 0, 2, 2}}},
	}, []HeapObservation{
		{Window: &WindowRef{2, 0, 2, 3}, Cells: []string{"0", "7", "0"}, Post: [][]string{{"7", "8"}}},
		{Window: &WindowRef{2, 0, 2, 3}, Cells: []string{"0", "0", "0"}, Post: [][]string{{"7", "8"}}},
	})
}

func TestHeapGrowthIntegration(t *testing.T) {
	const dir = "../../testdata/conformance/m17_storage"
	plan, p := heapIntegrationFixture(t, dir, "Grow")
	checkHeapBatch(t, dir, plan, p, []HeapCase{
		{ID: "fresh", Objects: [][]string{{"7", "8", "9"}}, Windows: []WindowRef{{1, 0, 2, 3}}},
	}, []HeapObservation{
		{Window: &WindowRef{2, 0, 4, 4}, Cells: []string{"7", "8", "7", "8"}, Post: [][]string{{"7", "8", "9"}}},
	})
}

func TestHeapSpareIntegration(t *testing.T) {
	const dir = "../../testdata/conformance/m17_storage"
	plan, p := heapIntegrationFixture(t, dir, "Spare")
	// No accessible cell can identify a zero-capacity result's backing.
	// A nil slice still differs from a non-nil empty slice.
	checkHeapBatch(t, dir, plan, p, []HeapCase{
		{ID: "nil", Windows: []WindowRef{{}}},
		{ID: "empty", Objects: [][]string{{}}, Windows: []WindowRef{{1, 0, 0, 0}}},
		{ID: "exhausted", Objects: [][]string{{"7"}}, Windows: []WindowRef{{1, 0, 1, 1}}},
	}, []HeapObservation{
		{Window: &WindowRef{}},
		{Window: &WindowRef{Object: 2}, Post: [][]string{{}}},
		{Window: &WindowRef{Object: 2}, Post: [][]string{{"7"}}},
	})
}

func TestHeapTripleSignature(t *testing.T) {
	dir := "../../testdata/conformance/m36_pointers"
	plan, p := heapIntegrationFixture(t, dir, "Select")
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var restored core.Program
	if err := json.Unmarshal(data, &restored); err != nil {
		t.Fatal(err)
	}
	// Replay a fresh plan against restored IR. The third root aliases
	// the first, and both boolean arguments follow the snapshots.
	checkHeapBatch(t, dir, plan, &restored, []HeapCase{
		{ID: "shared", Objects: [][]string{{"3"}, {"9"}}, Roots: []int{1, 2, 1}, Args: []string{"false", "false"}},
	}, []HeapObservation{
		{Results: []string{"4"}, Post: [][]string{{"4"}, {"9"}, {"4"}}},
	})
}
