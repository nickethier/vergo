package service

import (
	"bytes"
	"fmt"
	"math"
	"regexp"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/induction"
	"github.com/nickethier/vergo/internal/structured"
)

// Match the actual reviewed shop IR, then independently reconstruct the
// examples emitted by compiled Go. TestDifferential audits the bound
// induction theorem and all examples. The structured suite discharges
// the three range conditions separately for each supported word width.
func checkInduction(t *testing.T, dir string, f feature, src, examples []byte) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	r, err := core.Rules(dir, regexp.MustCompile("^"+regexp.QuoteMeta(f.rule)+"$"), ".")
	if err != nil || len(r.Errors) != 0 || len(r.Rules) != 1 || r.Rules[0].Status != core.RuleReady {
		t.Fatalf("%v %+v", err, r.Errors)
	}
	p := r.Rules[0].Program
	plan, err := induction.Generate(p)
	if err != nil {
		t.Fatal(err)
	}
	goals, err := induction.Check(p, plan)
	if err != nil || len(goals) != 3 {
		t.Fatalf("range obligations: %v %v", goals, err)
	}
	if err := induction.BindTheorem(plan.Invariant, src); err != nil {
		t.Fatal(err)
	}
	if induction.BindTheorem(plan.Invariant, append(bytes.Clone(src), '\n')) == nil {
		t.Fatal("accepted altered theorem source")
	}
	eval := func(q *core.Program, args ...core.Value) uint64 {
		v, err := core.Eval(q, args)
		if err != nil || len(v) != 1 {
			t.Fatal(v, err)
		}
		return v[0].Word
	}
	var out strings.Builder
	words := []uint64{9, math.MaxUint64, 1, 0, 9}
	texts := []string{"outside", "", "a\x00", "\xff", "a\x00"}
	views := []structured.View{{}, {Object: 1}}
	for lo := 0; lo <= len(words); lo++ {
		for hi := lo; hi <= len(words); hi++ {
			views = append(views, structured.View{Object: 2, Offset: lo, Len: hi - lo, Cap: len(words) - lo})
		}
	}
	views = append(views, structured.View{Object: 2, Offset: 1, Len: 2, Cap: 2})
	for _, v := range views {
		size := 0
		if v.Object == 2 {
			size = len(words)
		}
		if err := v.Validate(size); err != nil {
			t.Fatal(err)
		}
		typ := "BitVec 64"
		elements := make([]string, size)
		if plan.Invariant == induction.Membership {
			typ = "List UInt8"
		}
		for i := range elements {
			if plan.Invariant == induction.SumSuffix {
				elements[i] = fmt.Sprint(words[i])
			} else {
				_, elements[i] = rawBytes(texts[i])
			}
		}
		backing := "none"
		if v.Object != 0 {
			backing = "(some [" + strings.Join(elements, ",") + "])"
		}
		visible := fmt.Sprintf("(visible (α := %s) %s %d %d %d)", typ, backing, v.Offset, v.Len, v.Cap)
		var xs core.Value
		for i := 0; i < v.Len; i++ {
			j, err := v.Index(i, size)
			if err != nil {
				t.Fatal(err)
			}
			if plan.Invariant == induction.SumSuffix {
				xs.Slice = append(xs.Slice, words[j])
			} else {
				x, _ := rawBytes(texts[j])
				xs.Fields = append(xs.Fields, x)
			}
		}
		if plan.Invariant == induction.SumSuffix {
			fmt.Fprintf(&out, "example : %s.map sumProbe = some (%d, %t) := by decide\n", visible, eval(p.Callees[0], xs), eval(p, xs) != 0)
			continue
		}
		ok := eval(p, xs) != 0
		for _, needle := range []string{"outside", "", "a\x00", "\xff", "missing"} {
			x, repr := rawBytes(needle)
			fmt.Fprintf(&out, "example : %s.map (fun xs => containsProbe xs %s) = some (%t, %t) := by decide\n", visible, repr, eval(p.Callees[0], xs, x) != 0, ok)
		}
	}
	if out.String() != string(examples) {
		t.Fatalf("compiled Go and semantic IR disagree:\n%s\n%s", out.String(), examples)
	}
}

func rawBytes(s string) (core.Value, string) {
	var v core.Value
	var words []string
	for _, b := range []byte(s) {
		v.Slice = append(v.Slice, uint64(b))
		words = append(words, fmt.Sprint(b))
	}
	return v, "[" + strings.Join(words, ",") + "]"
}
