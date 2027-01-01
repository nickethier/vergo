package modstate

import (
	"os"
	"regexp"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/induction"
)

func TestShopInduction(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, tc := range []struct {
		rule, target string
		inv          induction.Invariant
	}{{"RuleSumEmpty", "Sum", induction.SumSuffix}, {"RuleContainsFirst", "Contains", induction.Membership}} {
		r, err := core.Rules("../../testdata/rules/shop", regexp.MustCompile("^"+tc.rule+"$"), ".")
		if err != nil || len(r.Errors) != 0 || len(r.Rules) != 1 || r.Rules[0].Status != core.RuleReady {
			t.Fatalf("%s %v %v", tc.rule, err, r.Errors)
		}
		p := r.Rules[0].Program
		proof, err := os.ReadFile("../proofbench/service/" + tc.target + ".lean")
		if err != nil {
			t.Fatal(err)
		}
		check, err := BindLoop(p, proof)
		if err != nil {
			t.Fatal(err)
		}
		if check.Target.Name != tc.target || check.Derivation.Invariant != tc.inv || len(check.Required) != 3 {
			t.Fatal("wrong loop contract")
		}
		if err := check.Validate(p, proof); err != nil {
			t.Fatal(err)
		}
		broken := check
		broken.Required = broken.Required[1:]
		if broken.Validate(p, proof) == nil {
			t.Fatal("accepted dropped bound")
		}
		broken = check
		broken.Derivation.Remaining.Counter++
		if broken.Validate(p, proof) == nil || check.Validate(p, append(proof, ' ')) == nil {
			t.Fatal("accepted stale theorem or variant")
		}
	}
}
