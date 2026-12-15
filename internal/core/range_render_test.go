package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// A temporary export lets the host execute the same unexported helper
// loaded by Vergo. No overlay is used during extraction or verification.
func nativeRangeCases(t *testing.T) string {
	t.Helper()
	bridge := `package slices
func VergoRange(xs []uint64, a,b int) { reverseRangeOrdered(xs,a,b) }
`
	main := `package main
import ("encoding/json"; "os"; "slices")
func main(){
 out:=json.NewEncoder(os.Stdout)
 for _,xs:=range [][]uint64{{},{9,0,1<<63,3,3,^uint64(0),8}} {
  for lo:=0;lo<=len(xs);lo++ {
   for hi:=lo;hi<=len(xs);hi++ {
    ys:=slices.Clone(xs)
    slices.VergoRange(ys,lo,hi)
    if err:=out.Encode([]any{xs,lo,hi,ys});err!=nil{panic(err)}
   }
  }
 }
}
`
	raw := runSliceBridge(t, runtime.GOOS, runtime.GOARCH, "reverseRangeOrdered", bridge, main, nil)
	rows := strings.Split(strings.TrimSpace(string(raw)), "\n")
	if len(rows) != 37 {
		t.Fatalf("unexpected native output: %s", raw)
	}
	var cases strings.Builder
	for _, row := range rows {
		var fields [4]json.RawMessage
		if err := json.Unmarshal([]byte(row), &fields); err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&cases, "example : implementation %s %s %s = some %s := by decide\n", fields[0], fields[1], fields[2], fields[3])
	}
	return cases.String()
}

func TestReverseRangeLean(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	cases := nativeRangeCases(t)
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "slices", "reverseRangeOrdered")
			if _, err := core.Render(p, "reverse"); err == nil {
				t.Fatal("accepted unary contract for ternary function")
			}
			model, err := core.Render(p, "reverse-range")
			if err != nil {
				t.Fatal(err)
			}
			automatic, err := core.Render(p, "auto")
			if err != nil || automatic != model || strings.Contains(model, "def onView") {
				t.Fatalf("expected direct rendering of whole backing array: %v", err)
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + cases + audit); err != nil {
				t.Fatalf("%v\n%.1500s", err, out)
			}
		})
	}
}
