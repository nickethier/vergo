package modpilot

import (
	"errors"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestAdvisoryIsolation(t *testing.T) {
	req := Request{Action: "status", Dir: ".", Scope: mc.Selection{Patterns: []string{"../condition/testdata/safety"}}, Safety: true}
	plain := Run(t.Context(), req)
	req.Suggest = true
	r := Run(t.Context(), req)
	if len(plain.Advice) != 0 || len(r.Advice) != 8 {
		t.Fatal(r)
	}
	wrapped, ordered := false, false
	for _, a := range r.Advice {
		switch a.Target.Name {
		case "Wrapped":
			wrapped = a.Condition == "(uint8(x + 1) != 0)"
		case "Ordered":
			ordered = ordered || a.Condition == "(x != 0) ⇒ (y != 0)"
		}
	}
	if !wrapped || !ordered {
		t.Fatal(r.Advice)
	}
	r.Advice = nil
	if !reflect.DeepEqual(r, plain) {
		t.Fatal("advice altered status")
	}
	req.Scope.Patterns = []string{"./missing"}
	appendAdvice(t.Context(), req, &r)
	if len(r.Advice) != 1 || r.Advice[0].Condition != "" || !strings.Contains(r.Advice[0].Detail, "unavailable") {
		t.Fatal(r.Advice)
	}
	r.Advice = nil
	if !reflect.DeepEqual(r, plain) {
		t.Fatal("failed advice altered status")
	}
}

func TestAdvisoryDisplayLimit(t *testing.T) {
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}}
	for i := uint32(0); i < 50; i++ {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{i, i}})
		s.Conclusion = i + 1
	}
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	if text, _, err := adviceFormula(condition.SafetySite{Goal: o, Inputs: []string{"flag"}}); text != "" || !errors.Is(err, logic.ErrLimit) {
		t.Fatalf("accepted unbounded rendering: %v", err)
	}
}
