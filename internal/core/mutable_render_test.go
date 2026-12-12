package core_test

import (
	"fmt"
	"math"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func leanNatList(xs []uint64) string {
	words := make([]string, len(xs))
	for i, x := range xs {
		words[i] = strconv.FormatUint(x, 10)
	}
	return "[" + strings.Join(words, ", ") + "]"
}

func TestReverseModel(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for _, target := range []struct {
		arch string
		bits int
	}{{"amd64", 64}, {"386", 32}} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			p := evalLoad(t, ".", "slices", "Reverse")
			if p.Bits != target.bits {
				t.Fatalf("target width: got %d, want %d", p.Bits, target.bits)
			}
			model, err := core.Render(p, "reverse")
			if err != nil {
				t.Fatal(err)
			}
			var replay strings.Builder
			for _, view := range []struct {
				backing []uint64
				lo, hi  int
			}{
				{nil, 0, 0},
				{[]uint64{12, 34}, 1, 1},
				{[]uint64{12, 34, 56}, 1, 2},
				{[]uint64{1, 2, 3}, 0, 3},
				{[]uint64{1, 2, 3, 4}, 0, 4},
				{[]uint64{12, 34, 1, 2, 3, 56, 78}, 2, 5},
				{[]uint64{99, 0, 1<<31 - 1, 1 << 31, math.MaxUint32, 1 << 32, 1<<63 - 1, 1 << 63, math.MaxUint64, 88}, 1, 9},
			} {
				backing := leanNatList(view.backing)
				before := leanNatList(view.backing[:view.lo])
				xs := leanNatList(view.backing[view.lo:view.hi])
				after := leanNatList(view.backing[view.hi:])
				slices.Reverse(view.backing[view.lo:view.hi])
				fmt.Fprintf(&replay, "example : onView %s %s %s = some %s := by decide\n",
					before, xs, after, leanNatList(view.backing))
				fmt.Fprintf(&replay, "example : onRange %s %d %d = some %s := by decide\n", backing, view.lo, view.hi, leanNatList(view.backing))
			}
			replay.WriteString("example : onRange [1,2] 2 1 = none := by decide\nexample : onRange [1,2] 1 3 = none := by decide\n")
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
				t.Fatalf("native replay: %v\n%.1500s", err, out)
			}

			// Make the second write use the original right-hand value.
			// Only change the executable step, leaving the quoted program intact.
			const readLeft = "((mem[i.toNat]?).getD 0)"
			const readRight = "((mem[j.toNat]?).getD 0)"
			cut := strings.LastIndex(model, "-- Agreement certificate")
			step := strings.Index(model, "\ndef step ")
			if step < 0 || cut < step || strings.Count(model[step:cut], readLeft) != 1 {
				t.Fatal("expected one executable read of the left swap operand")
			}
			mutant := model[:step] + strings.Replace(model[step:cut], readLeft, readRight, 1)
			const probe = "\nexample : implementation [1, 2] = some [2, 2] := by decide\n"
			const typeAudit = "\ntheorem checked : True := trivial\n#print axioms checked\n"
			if _, out, err := check.Run(mutant + probe + typeAudit); err != nil {
				t.Fatalf("mutant failed to type-check or changed the wrong behavior: %v\n%.1500s", err, out)
			}
			if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("expected Lean to reject corrupted swap agreement: %v\n%.1500s", err, out)
			}
		})
	}
}
