package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const compositeFixture = "../../testdata/conformance/m37_composites"

func TestCompositeSpecialization(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, bad := range []string{
		"Dot[[3]uint8,uint8]", "Dot[[2]uint8,uint16]", "Dot[Block[uint32],uint32]",
		"Phantom[uint16]", "Dot[Block,uint8]", "Dot[Block[uint8,uint16],uint8]", "Dot[[16385]uint8,uint8]",
	} {
		if _, err := core.Load(compositeFixture, ".", bad); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
	const block = "example.org/vergo/conformance/m37.Block[uint16]"
	roots, err := core.LoadRoots(compositeFixture, ".", []string{"Dot[[2]uint16,uint16]", "Dot[Block[uint16],uint16]"})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(roots[0].Inputs, roots[1].Inputs) {
		t.Fatal("expected identical representations")
	}
	for i, name := range []string{"[2]uint16", block} {
		p := roots[i]
		_, receipt, err := core.RenderWithInterface(p, "auto")
		if err != nil || !slices.Equal(p.TypeArgs, []string{name, "uint16"}) || !slices.Equal(receipt.TypeArgs, p.TypeArgs) {
			t.Fatalf("lost nominal identity %s: %v %v %v", name, p.TypeArgs, receipt.TypeArgs, err)
		}
	}
}

func TestCompositeSpecializationOracle(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, compositeFixture, ".", "Energy")
			data, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var q core.Program
			if err := json.Unmarshal(data, &q); err != nil {
				t.Fatal(err)
			}
			model, receipt, err := core.RenderWithInterface(&q, "auto")
			if err != nil || receipt.Bits != bits || len(receipt.Callees) != 2 {
				t.Fatalf("receipt: %+v %v", receipt, err)
			}
			for i, typ := range []string{"uint8", "uint16"} {
				child := receipt.Callees[i]
				block := "example.org/vergo/conformance/m37.Block[" + typ + "]"
				if !slices.Equal(child.TypeArgs, []string{typ}) || len(child.Callees) != 1 || !slices.Equal(child.Callees[0].TypeArgs, []string{block, typ}) {
					t.Fatalf("forwarding %s: %+v", typ, child)
				}
			}
			cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestNative$", ".")
			cmd.Dir = compositeFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			var probes strings.Builder
			count := 0
			for line := range strings.SplitSeq(string(raw), "\n") {
				row, ok := strings.CutPrefix(line, fmt.Sprintf("energy/%d ", bits))
				if !ok {
					continue
				}
				var x, y, z, w, want uint64
				if _, err := fmt.Sscan(row, &x, &y, &z, &w, &want); err != nil {
					t.Fatal(err)
				}
				for _, program := range []*core.Program{p, &q} {
					got, err := core.Eval(program, []core.Value{{Slice: []uint64{x, y}}, {Slice: []uint64{z, w}}})
					if err != nil || len(got) != 1 || got[0].Word != want {
						t.Fatalf("%s: %v %v", row, got, err)
					}
				}
				for _, f := range []string{"implementation", "interpreted"} {
					fmt.Fprintf(&probes, "\nexample : %s #v[%d,%d] #v[%d,%d] = .done %d := by decide\n", f, x, y, z, w, want)
				}
				count++
			}
			if count != 12 {
				t.Fatalf("observations %d", count)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
				t.Fatalf("%v %.1000s", err, out)
			}
		})
	}
}
