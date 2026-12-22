package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestFuelLoopOutcomes(t *testing.T) {
	dir := t.TempDir()
	const src = `package typed
func Walk(x int, d int8, b bool) (int, int8, bool) {
	for b {
		x++
		d = 127 / d
		b = false
	}
	return x, d, !b
}`
	for name, data := range map[string]string{"go.mod": testutil.GoMod("typed"), "walk.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, dir, ".", "Walk")
			model, plan, err := core.RenderWithInterface(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if !plan.MayExhaust || !plan.MayPanic || plan.MayReject || len(plan.Results) != 3 ||
				len(plan.Binders) != 4 || !plan.Binders[3].Padding || plan.Binders[3].Name != "fuel" ||
				!strings.Contains(model, plan.Declaration) {
				t.Fatalf("bad typed loop interface: %+v", plan)
			}

			data, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var decoded core.Program
			if err := json.Unmarshal(data, &decoded); err != nil {
				t.Fatal(err)
			}
			core.RestoreInputNames(&decoded, p)
			if replay, err := core.Render(&decoded, "auto"); err != nil || replay != model {
				t.Fatalf("loop changed across IR round trip: %v", err)
			}
			// The walk body increments x and divides only on the true path.
			// Moving the checks to its sibling must invalidate the model.
			yes, no := decoded.Step.Yes, decoded.Step.No
			yes.Checks, no.Checks = no.Checks, yes.Checks
			if err := core.Validate(&decoded); err == nil {
				t.Fatal("accepted checks from the wrong branch")
			}

			sign := uint64(1) << (p.Bits - 1)
			checkEval(t, p, fields(sign-1, 1, 1).Fields, nil, -sign, 127, 1)
			args := fields(7, 0, 1).Fields
			if _, err := core.EvalFuel(p, args, 0); !errors.Is(err, core.ErrFuel) {
				t.Fatalf("before division: %v", err)
			}
			if _, err := core.EvalFuel(p, args, 1); !errors.Is(err, core.ErrDivideByZero) {
				t.Fatalf("at division: %v", err)
			}
			corrupt := *p
			corrupt.Slots = []string{"[]uint64"}
			if err := core.Validate(&corrupt); err == nil {
				t.Fatal("accepted a window as a scalar slot")
			}
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			cases := fmt.Sprintf(`
example : implementation 7 0 true 0 = .exhausted := by decide
example : implementation 7 0 true 1 = .panic := by decide
example : interpreted 7 0 false 1 = .done 7 0 true := by decide
example : implementation %d 1 true 2 = .done (-%d) 127 true := by decide
theorem checked : Agreement := validated
#print axioms checked
`, sign-1, sign)
			if _, out, err := check.Run(model + cases); err != nil {
				t.Fatalf("%v\n%.1800s", err, out)
			}
		})
	}
}
