package core_test

import (
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// A single helper graph is reused at entry, during the loop and on exit.
// Its arithmetic and ABI must agree even without a typed slice at the root.
func TestLoopHelperAgreement(t *testing.T) {
	enterProbeModule(t, `package probe
func Next(x uint32) uint32 { return x + 1 }
func Pick(x, y uint32, choose bool) uint32 {
 if choose { return Next(x) }
 return y
}
func Walk(n uint8, x uint32) uint32 {
 x = Pick(x, 0, true)
 for n != 0 {
  x = Pick(x, 5, n != 1)
  n--
 }
 return Pick(x, 0, true)
}`)
	p := evalLoad(t, ".", ".", "Walk")
	model, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if abi.Adapter != "fuel-step" || len(abi.Callees) != 1 || len(abi.Callees[0].Callees) != 1 {
		t.Fatalf("missing helper graph: %+v", abi)
	}
	for _, q := range []core.RenderInterface{abi.Callees[0], abi.Callees[0].Callees[0]} {
		if q.Adapter != "direct" || q.Results[0].LeanType != "BitVec 32" || q.MayExhaust || q.MayPanic || q.MayReject {
			t.Fatalf("helper: %+v", q)
		}
	}
	if _, err := exec.LookPath("lean"); err == nil {
		const test = `
example : implementation 0 4294967295 1 = .done 1 := by decide
example : interpreted 2 9 2 = .exhausted := by decide
example : implementation 2 9 3 = .done 6 := by decide
`
		if _, out, err := check.Run(model + test + pageOracleAudit); err != nil {
			t.Fatalf("%v %.1200s", err, out)
		}
	}
}
