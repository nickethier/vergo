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
