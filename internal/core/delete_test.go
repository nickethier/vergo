package core_test

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const deleteFixture = "../../testdata/conformance/m44_delete"

func TestDeleteStorage(t *testing.T) {
	storageOracle(t, deleteFixture, map[string]int{"Delete": 19})
}

func TestDeleteBounds(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, deleteFixture, "TestInvalidBounds")
			p := evalLoad(t, deleteFixture, ".", "Delete")
			restored, model := replayModel(t, p)
			_, receipt, err := core.RenderWithInterface(restored, "auto")
			if err != nil || receipt.InlinedStorage != "slices.Delete" || !slices.Equal(receipt.TypeArgs, []string{"[]uint64", "uint64"}) {
				t.Fatalf("missing specialization %+v %v", receipt, err)
			}
			var probes strings.Builder
			for _, bounds := range [][2]int{{1, 0}, {0, 2}, {2, 2}} {
				lo, hi := make([]uint64, bounds[0]), make([]uint64, bounds[1])
				for _, q := range []*core.Program{p, restored} {
					if out, err := core.Execute(q, []core.Value{{Slice: []uint64{7}}, {Slice: lo}, {Slice: hi}}); err != nil || out.Status != core.Panicked || !errors.Is(out.Cause, core.ErrBounds) {
						t.Fatalf("bounds %v: %+v %v", bounds, out, err)
					}
				}
				for _, fn := range []string{"implementation", "interpreted"} {
					fmt.Fprintf(&probes, "\n#guard %s (fun _ _ => 0) ⟨[7],[],0,0⟩ ⟨%s,[],0,0⟩ ⟨%s,[],0,0⟩ == none\n", fn, leanNatList(lo), leanNatList(hi))
				}
			}
			clearExpr := restored.Entry.No.Values[0]
			if clearExpr.Op != "clearSpare" {
				t.Fatal("missing spare clear")
			}
			clearExpr.Args[1].Args[1] = &core.Expr{Op: "const", Type: "int", Value: "0"}
			if core.Validate(restored) == nil {
				t.Fatal("accepted forged spare start")
			}
			if checkOracleLean(t, model, probes.String()) {
				bad := strings.Replace(model, "Storage.clearSpare ", "(fun (x _ : Window) => x) ", 1)
				// Exhibit an actual disagreement through capacity, so a failed
				// proof or elaboration timeout cannot pass the mutation test.
				prefix, _, ok := strings.Cut(bad, "theorem validated : Agreement")
				if !ok {
					t.Fatal("missing agreement proof")
				}
				const witness = `
theorem checked : ¬ Agreement := by
  intro h
  have unequal : implementation (fun _ _ => 0) ⟨[7,8],[],0,0⟩ ⟨[],[],0,0⟩ ⟨[0],[],0,0⟩ ≠
                 interpreted (fun _ _ => 0) ⟨[7,8],[],0,0⟩ ⟨[],[],0,0⟩ ⟨[0],[],0,0⟩ := by decide
  exact unequal (h _ _ _ _)
#print axioms checked
`
				if _, out, err := check.Run(prefix + witness); err != nil {
					t.Fatalf("lost clear: %v %.700s", err, out)
				}
			}
		})
	}
}

func TestDeleteMetadata(t *testing.T) {
	p := evalLoad(t, deleteFixture, ".", "Delete")
	for name, mutate := range map[string]func(*core.Program){
		"missing origin":    func(q *core.Program) { q.InlinedStorage = "" },
		"invalid origin":    func(q *core.Program) { q.InlinedStorage = "slices." },
		"invalid arguments": func(q *core.Program) { q.TypeArgs = []string{"[]byte", "byte"} },
		"missing arguments": func(q *core.Program) { q.TypeArgs = nil },
		"truncated window":  func(q *core.Program) { q.Entry.No.Values[0].Args[1].Args = nil },
		"truncated length":  func(q *core.Program) { q.Entry.No.Values[0].Args[1].Args[1].Args = nil },
	} {
		t.Run(name, func(t *testing.T) {
			q, _ := replayModel(t, p)
			mutate(q)
			if core.Validate(q) == nil {
				t.Fatal("accepted corrupt storage IR")
			}
		})
	}
	q := evalLoad(t, searchFixture, ".", "Named")
	q.InlinedStorage = p.InlinedStorage
	if core.Validate(q) == nil {
		t.Fatal("accepted storage helper on value IR")
	}
}
