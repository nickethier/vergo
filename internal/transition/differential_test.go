package transition_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/examples/sum"
	"github.com/nickethier/vergo/internal/transition"
	"github.com/nickethier/vergo/internal/transition/testdata/bytecases"
)

const casesPkg = "./testdata/bytecases"

type loopCase struct {
	pkg, name string
	slots     int
	native    func(uint8) uint8
}

var byteLoops = []loopCase{
	{"../../examples/sum", "Sum8", 2, sum.Sum8},
	{casesPkg, "Countdown", 1, bytecases.Countdown},
	{casesPkg, "Fibonacci", 3, bytecases.Fibonacci},
	{casesPkg, "Branch", 2, bytecases.Branch},
	{casesPkg, "DropLast", 2, bytecases.DropLast},
}

func (c loopCase) load(t *testing.T) *transition.Program {
	t.Helper()
	p, err := transition.Load(".", c.pkg, c.name)
	if err != nil {
		t.Fatal(err)
	}
	if err := transition.Validate(p); err != nil {
		t.Fatal(err)
	}
	if len(p.Slots) != c.slots {
		t.Fatalf("got %d slots, want %d", len(p.Slots), c.slots)
	}
	return p
}

var stalled = loopCase{casesPkg, "Stalled", 1, nil}

func TestByteDifferential(t *testing.T) {
	for _, c := range byteLoops {
		t.Run(c.name, func(t *testing.T) {
			p := c.load(t)
			for n := range 256 {
				input := uint8(n)
				want := c.native(input)
				got, err := transition.Eval(p, []uint8{input}, 256)
				if err != nil || got != want {
					t.Fatalf("input %d: native %d, IR %d (%v)", n, want, got, err)
				}
			}
		})
	}
	if sum.Sum8(2) != 1 || bytecases.DropLast(2) != 0 {
		t.Fatal("dropped addition must break the sum at n=2")
	}
	// Fuel exhaustion can occur on a terminating loop. Sum8(255) needs 255
	// increments plus one final visit to observe the exit condition.
	p := byteLoops[0].load(t)
	for n := range 256 {
		in := []uint8{uint8(n)}
		if _, err := transition.Eval(p, in, n); !errors.Is(err, transition.ErrFuel) {
			t.Fatalf("Sum8(%d) with %d visits: %v", n, n, err)
		}
		if got, err := transition.Eval(p, in, n+1); err != nil || got != uint8(n*(n-1)/2) {
			t.Fatalf("Sum8(%d) with %d visits: %d, %v", n, n+1, got, err)
		}
	}
	p = stalled.load(t)
	if _, err := transition.Eval(p, []uint8{255}, 256); !errors.Is(err, transition.ErrFuel) {
		t.Fatalf("Stalled(255): %v", err)
	}
	if got, err := transition.Eval(p, []uint8{254}, 256); err != nil || got != 254 {
		t.Fatalf("Stalled(254): %d, %v", got, err)
	}
}

func TestByteLeanDifferential(t *testing.T) {
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("Lean 4.22 required")
	}
	for _, c := range append(byteLoops, stalled) {
		t.Run(c.name, func(t *testing.T) {
			model, err := transition.Render(c.load(t))
			if err != nil {
				t.Fatal(err)
			}
			var source strings.Builder
			source.WriteString(model)
			// Exhaustive execution is a differential test, separate from the Lean
			// proof. Kernel reduction duplicates both recursive Fibonacci operands.
			// Execute eagerly instead. 256 is outside the byte range and marks none.
			source.WriteString("\n#eval (List.range 256).map (fun i => (implementation i).getD 256)\n")
			path := filepath.Join(t.TempDir(), c.name+".lean")
			if err := os.WriteFile(path, []byte(source.String()), 0600); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(t.Context(), 90*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, lean, "-DwarningAsError=true", path)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("generated Lean execution: %v\n%s", err, out)
			}
			var got []int
			if e := json.Unmarshal(out, &got); e != nil || len(got) != 256 {
				t.Fatalf("invalid Lean results: %v %s", e, out)
			}
			for i, r := range got {
				var want int
				if c.native != nil {
					want = int(c.native(uint8(i)))
				} else if i == 255 {
					want = 256
				} else {
					want = (i + 1) &^ 1
				}
				if r != want {
					t.Fatalf("input %d: Lean returned %d, expected %d", i, r, want)
				}
			}
		})
	}
}
