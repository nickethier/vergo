package structured

import (
	"os/exec"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/leanengine"
)

func TestCheckRange(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("requires Lean 4.22.0")
	}
	a, err := leanengine.New(t.Context(), leanengine.Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer a.Close()
	for _, width := range []uint8{32, 64} {
		claims, err := RangeChecks(width)
		if err != nil || len(claims) != 3 {
			t.Fatal(width, err)
		}
		for _, c := range claims {
			r := engine.Request{ID: c.Origin.Site, Goal: c.Claim, Allowed: engine.Lean, Policy: engine.RequireLean, Budget: time.Minute}
			v, e := engine.Execute(t.Context(), r, engine.Lean, a)
			if e != nil || v.Status != engine.Candidate {
				t.Error(c.Origin, e, v.Status, v.Reason)
				continue
			}
			_, e = a.Check(t.Context(), r, v)
			if e != nil {
				t.Fatal(e)
			}
		}
	}
}
