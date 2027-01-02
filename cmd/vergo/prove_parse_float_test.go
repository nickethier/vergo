package main

import (
	"encoding/json"
	"os/exec"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestProveParseFloat(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	writeSetupFile(t, "go.mod", "module example.org/amount\n\ngo 1.26\n")
	writeSetupFile(t, "amount.go", `package amount
import (
	"math"
	"strconv"
)

func Amount(s string) float64 {
	x, err := strconv.ParseFloat(s, 64)
	if err != nil || math.IsNaN(x) || math.IsInf(x, 0) || math.Signbit(x) {
		return 0
	}
	return x
}
func Raw(s string) (float64, error) { return strconv.ParseFloat(s, 64) }
func Identity(x int) int {return x}
`)
	writeSetupFile(t, "amount_test.go", `package amount
import "math"

func RuleAmount(s string) bool {
	x := Amount(s)
	return !math.IsNaN(x) && !math.IsInf(x, 0) && !math.Signbit(x)
}
func RuleFailure(s string) bool {
	x, err := Raw(s)
	return err == nil || math.Float64bits(x) == 0 || math.IsInf(x, 0)
}
func RuleIdentity(x int) bool { return Identity(x) == x }
func RuleFinite(n int) bool {x,e:=Raw("+Inf"); return n!=0 || e!=nil || !math.IsInf(x,0)}
func RuleOrdered(n int) bool {x,e:=Raw("NaN"); return n!=0 || e!=nil || x==x}
func RulePositiveSign(n int) bool {x,e:=Raw("-0"); return n!=0 || e!=nil || !math.Signbit(x)}
`)
	var report provedReport
	if err := json.Unmarshal(moduleJSON(t, "rule_broken", "verify", "./..."), &report); err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"RuleAmount": "proved", "RuleFailure": "proved", "RuleIdentity": "proved",
		"RuleFinite": "broken", "RuleOrdered": "broken", "RulePositiveSign": "broken",
	}
	for _, r := range report.Rules {
		if want[r.Name] != r.Status {
			t.Errorf("%s: %+v", r.Name, r)
		}
		if r.Status == "proved" && slices.Contains(r.Assumptions, core.ParseFloatAssumption) != (r.Name == "RuleAmount" || r.Name == "RuleFailure") {
			t.Errorf("%s assumptions: %v", r.Name, r.Assumptions)
		}
		delete(want, r.Name)
	}
	if len(want) != 0 {
		t.Errorf("missing rules: %v", want)
	}
}
