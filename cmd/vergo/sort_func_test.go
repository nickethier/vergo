//go:build stdlib

package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

// TestSortStableFuncMutations makes changes that still sort, but let elements
// that compare as equal change places. It also breaks the search for the cuts.
func TestSortStableFuncMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proofs, err := filepath.Abs("../../stdlib/slices/sortfunc")
	if err != nil {
		t.Fatal(err)
	}
	dir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(dir)), "zsortanyfunc.go"))
	if err != nil {
		t.Fatal(err)
	}
	sorting := "package sorting\n\nimport \"cmp\"\n\nfunc byKey(a, b uint64) int { return cmp.Compare(a>>32, b>>32) }\n"
	for _, name := range []string{"insertionSortCmpFunc", "symMergeCmpFunc", "rotateCmpFunc", "swapRangeCmpFunc"} {
		_, body, found := strings.Cut(string(source), "func "+name+"[E any](")
		body, _, end := strings.Cut(body, "\n}\n")
		if !found || !end {
			t.Fatalf("%s has another form in this Go release", name)
		}
		sorting += "\nfunc " + name + "(" + strings.NewReplacer("[]E", "[]uint64", ", cmp func(a, b E) int", "", ", cmp)", ")", "cmp(", "byKey(").Replace(body) + "\n}\n"
	}
	proof := func(name string) string { return filepath.Join(proofs, name+".proof") }
	insertion := []string{"-spec", "insertion-stable-by-key", "-func", "insertionSortCmpFunc",
		"-proof", proof("InsertionStable"), "-helper-proof", proof("Compare")}
	merge := []string{"-spec", "sym-merge-by-key", "-func", "symMergeCmpFunc", "-proof", proof("SymMerge"),
		"-helper-proof", "less-by-key=" + proof("Compare"), "-helper-proof", "rotate=" + proof("Rotate"),
		"-helper-proof", "swap-range=" + proof("SwapRange")}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	for _, tc := range []struct {
		name, old, new, status string
		args                   []string
	}{
		{"insertion", "", "", "model_proved", insertion},
		{"insertion moves equal elements", "byKey(data[j], data[j-1]) < 0", "byKey(data[j], data[j-1]) <= 0", "unknown", insertion},
		{"merge", "", "", "model_proved", merge},
		{"first element after equal ones", "byKey(data[h], data[a]) < 0", "byKey(data[h], data[a]) <= 0", "unknown", merge},
		{"last element before equal ones", "!(byKey(data[m], data[h]) < 0)", "byKey(data[h], data[m]) < 0", "unknown", merge},
		{"cut between equal elements", "!(byKey(data[p-c], data[c]) < 0)", "byKey(data[c], data[p-c]) < 0", "unknown", merge},
		{"half left out", "if mid < end && end < b {", "if mid < end && end < b-1 {", "unknown", merge},
	} {
		t.Run(tc.name, func(t *testing.T) {
			changed := strings.Replace(sorting, tc.old, tc.new, 1)
			if tc.old != "" && changed == sorting {
				t.Fatal("the change does not apply")
			}
			t.Chdir(t.TempDir())
			for file, data := range map[string]string{"go.mod": testutil.GoMod("example.org/sorting"), "sorting.go": changed} {
				if err := os.WriteFile(file, []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			got := replayCheck(t, tc.status, append([]string{"-profile", "mutable", "-pkg", "."}, tc.args...)...)
			if tc.status != "model_proved" && !strings.Contains(fmt.Sprint(got.Diagnostics), "error") {
				t.Fatalf("no error from Lean: %.800s", got.Diagnostics)
			}
		})
	}
}

// TestSortFuncMutations breaks a copy of Go's insertion sort and the comparison.
// The proofs for slices.SortFunc have to notice.
func TestSortFuncMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proofs, err := filepath.Abs("../../stdlib/slices/sortfunc")
	if err != nil {
		t.Fatal(err)
	}
	dir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(dir)), "zsortanyfunc.go"))
	if err != nil {
		t.Fatal(err)
	}
	_, body, found := strings.Cut(string(source), "func insertionSortCmpFunc[E any](data []E, a, b int, cmp func(a, b E) int) {")
	body, _, end := strings.Cut(body, "\n}\n")
	if !found || !end {
		t.Fatal("insertionSortCmpFunc has another form in this Go release")
	}
	sorting := "package sorting\n\nimport \"cmp\"\n\nfunc byKey(a, b uint64) int { return cmp.Compare(a>>32, b>>32) }\n\n" +
		"func insertionSortCmpFunc(data []uint64, a, b int) {" + strings.ReplaceAll(body, "cmp(", "byKey(") + "\n}\n"

	args := []string{"-profile", "mutable", "-pkg", ".", "-spec", "insertion-by-key", "-func", "insertionSortCmpFunc",
		"-proof", filepath.Join(proofs, "InsertionSort.proof"), "-helper-proof", filepath.Join(proofs, "Compare.proof")}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	for i, tc := range []struct{ name, old, new, status string }{
		{"original", "", "", "model_proved"},
		{"one element too few", "j > a &&", "j > a+1 &&", "unknown"},
		{"wrong order", "cmp.Compare(a>>32, b>>32)", "cmp.Compare(b>>32, a>>32)", "unknown"},
		{"other half", "cmp.Compare(a>>32, b>>32)", "cmp.Compare(a&0xffffffff, b&0xffffffff)", "unknown"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			changed := strings.Replace(sorting, tc.old, tc.new, 1)
			if i != 0 && changed == sorting {
				t.Fatal("the change does not apply")
			}
			t.Chdir(t.TempDir())
			for file, data := range map[string]string{"go.mod": testutil.GoMod("example.org/sorting"), "sorting.go": changed} {
				if err := os.WriteFile(file, []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			got := replayCheck(t, tc.status, args...)
			if tc.status != "model_proved" && !strings.Contains(fmt.Sprint(got.Diagnostics), "error") {
				t.Fatalf("no error from Lean: %.800s", got.Diagnostics)
			}
		})
	}
}
