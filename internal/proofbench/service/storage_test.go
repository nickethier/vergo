package service

import (
	"errors"
	"fmt"
	"math"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
	"github.com/nickethier/vergo/internal/structured"
)

// Use the same two reviewed files as the compiled test. Reconstruct the
// complete table independently with core's evaluator before Lean checks it.
func checkStorage(t *testing.T, dir string, f feature, examples []byte) {
	start := time.Now()
	t.Setenv("GOWORK", "off")
	r, err := core.Rules(dir, regexp.MustCompile("^"+regexp.QuoteMeta(f.rule)+"$"), ".")
	if err != nil || len(r.Errors) != 0 || len(r.Rules) != 1 || r.Rules[0].Status != core.RuleReady {
		t.Fatalf("%v %+v", err, r.Errors)
	}
	p := r.Rules[0].Program
	if err := core.Validate(p); err != nil || len(p.Callees) != 1 {
		t.Fatalf("%v %+v", err, p)
	}
	callee := p.Callees[0]
	eval := func(p *core.Program, args ...core.Value) []core.Value {
		v, err := core.Eval(p, args)
		if err != nil {
			t.Fatal(err)
		}
		return v
	}
	var state *logic.Obligation
	switch f.module {
	case "State":
		state, _, err = condition.InventoryGoal(r.Rules[0])
		if err != nil {
			t.Fatal(err)
		}
	case "Withdraw":
		if _, err := structured.ReceiverFrames(callee, nil); !errors.Is(err, structured.ErrUnsupported) {
			t.Fatalf("accepted empty write frame: %v", err)
		}
		claims, err := structured.ReceiverFrames(callee, []string{"Balance"})
		if err != nil || len(claims) != 3 {
			t.Fatalf("want three receiver exits: %v, %v", claims, err)
		}
		for i, x := range claims {
			req := engine.Request{ID: x.Origin.Site, Goal: x.Claim, Allowed: engine.Native, Policy: engine.RequireNative, Budget: time.Second}
			a, err := engine.Execute(t.Context(), req, engine.Native, native.Runner{})
			if err != nil || a.Status != engine.Candidate {
				t.Fatalf("exit %d: %v %+v", i, err, a)
			}
			if _, err := certificate.Check(t.Context(), x.Claim, a.Artifact.Bytes); err != nil {
				t.Fatal(err)
			}
		}
	}
	var out strings.Builder
	words := []int64{math.MinInt64, math.MinInt64 + 1, -2, -1, 0, 1, 2, math.MaxInt64 - 1, math.MaxInt64}
	for _, v := range words {
		x := core.Value{Word: uint64(v)}
		if state != nil {
			edit := eval(callee, x)[0].Word != 0
			ok := eval(p, x)[0].Word != 0
			if got, err := state.Eval([]uint64{x.Word}); err != nil || got != ok {
				t.Fatal(got, err)
			}
			fmt.Fprintf(&out, "example : stateProbe %d = (%t, %t) := by decide\n", x.Word, edit, ok)
			continue
		}
		for _, n := range words {
			amount := core.Value{Word: uint64(n)}
			result := eval(callee, core.Value{Fields: []core.Value{x}}, amount)
			ok := eval(p, x, amount)[0].Word != 0
			fmt.Fprintf(&out, "example : withdrawProbe %d %d = (%d, %t, %t) := by decide\n", x.Word, amount.Word, result[1].Fields[0].Word, result[0].Word == 0, ok)
		}
	}
	if out.String() != string(examples) {
		t.Fatalf("compiled Go and semantic IR disagree:\n%s\n%s", out.String(), examples)
	}
	t.Logf("storage IR comparison and frame checks %v", time.Since(start))
}
