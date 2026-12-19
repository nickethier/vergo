package core_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const helperViewFixture = "testdata/helperviews"

func TestStorageHelperViews(t *testing.T) {
	storageOracle(t, helperViewFixture, map[string]int{
		"ShiftRight": 8, "ShiftLeft": 8, "WatchAppend": 8,
		"AfterReturn": 8, "SavedRead": 8, "IndexWrite": 8, "ThroughHelper": 8, "Spare": 8,
	})
}

// The Lean storage projection checks visible and spare cells, origin, and
// offset. The Go adapter additionally preserves nil and pointer identity.
func TestStorageHelperSpareIdentity(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, helperViewFixture, ".", "Spare")
			restored, model := replayModel(t, p)
			checkOracleLean(t, model, `
-- The same zero-length result can be nil or non-nil. Recover the
-- distinction from the input flag at its preserved one-based origin.
#guard (implementation (fun _ _ => 0) ⟨[], [], 0, 0⟩).map (Storage.isNil (fun i => i == 1)) == some true
#guard (interpreted (fun _ _ => 0) ⟨[], [], 0, 0⟩).map (Storage.isNil (fun _ => false)) == some false
`)
			for _, q := range []*core.Program{p, restored} {
				for _, x := range [][]uint64{nil, {}, ([]uint64{7, 8})[:1]} {
					result, err := core.EvalFuel(q, []core.Value{{Slice: x}}, 0)
					if err != nil || len(result) != 1 {
						t.Fatal(result, err)
					}
					out := result[0].Slice
					if (x == nil) != (out == nil) || len(out) != 0 || cap(out) != cap(x)-len(x) {
						t.Fatalf("lost empty slice identity: %#v -> %#v", x, out)
					}
					if cap(out) > 0 && &out[:cap(out)][0] != &x[:cap(x)][len(x)] {
						t.Fatal("lost borrowed spare alias")
					}
				}
			}
		})
	}
}

func TestStorageIndexedStoreMutation(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		runNativeFixture(t, helperViewFixture, "TestIndexWriteMutation")
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}

	// Drop the write only in executable Lean. Keep the quotation,
	// interpreter, and original agreement statement unchanged.
	_, model := replayModel(t, evalLoad(t, helperViewFixture, ".", "IndexWrite"))
	executable, certificate, ok := strings.Cut(model, "-- Agreement certificate")
	if !ok || !strings.Contains(executable, "Storage.store ") {
		t.Fatal("missing executable store")
	}
	executable = strings.ReplaceAll(executable, "Storage.store ", "(fun (w : Window) (_ _ : Nat) => w) ")
	mutant := executable + "-- Agreement certificate" + certificate
	defs, _, ok := strings.Cut(mutant, "\ntheorem validated : Agreement")
	if !ok {
		t.Fatal("missing agreement statement")
	}
	const witness = `
example : implementation (fun _ _ => 0) ⟨[7], [], 1, 0⟩ = some ⟨[0,0,0], [0,0], 0, 1⟩ := by decide
example : interpreted (fun _ _ => 0) ⟨[7], [], 1, 0⟩ = some ⟨[0,0,7], [0,0], 0, 1⟩ := by decide
theorem checked : ¬ Agreement := by
  intro h
  have bad := h (fun _ _ => 0) ⟨[7], [], 1, 0⟩
  exact (by decide : implementation (fun _ _ => 0) ⟨[7], [], 1, 0⟩ ≠
    interpreted (fun _ _ => 0) ⟨[7], [], 1, 0⟩) bad
#print axioms checked
`
	if _, out, err := check.Run(defs + witness); err != nil {
		t.Fatalf("lost store witness: %v %.600s", err, out)
	}
}
