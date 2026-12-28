package try

import (
	"os/exec"
	"strings"
	"testing"
)

// The search tries UTC, two fixed zones, the local zone and nil.
func TestZones(t *testing.T) {
	dir := setup(t, map[string]string{
		"go.mod":      "module example.org/pay\n\ngo 1.21\n",
		"pay_test.go": "package pay\n",
		"till/till.go": `package till

import "time"

type Shop struct {
	Name string
	Zone *time.Location
}

func (s Shop) Hour(t time.Time) int { return t.In(s.Zone).Hour() }
`,
		"till/till_test.go": `package till

import "time"

func RuleHour(s Shop, t time.Time) bool      { return s.Zone == nil || s.Hour(t) == t.UTC().Hour() }
func RuleRange(s Shop, t time.Time) bool     { return s.Zone == nil || s.Hour(t) >= 0 && s.Hour(t) < 24 }
func RuleKnown(s *Shop) bool                 { return s == nil || s.Zone != nil }
func RuleSameZone(a, b *time.Location) bool  { return a == b || a == time.UTC }
func RuleLocal(z *time.Location) bool        { return z != time.Local }
`,
	})
	results := tryAll(t, dir, "example.org/pay/till")
	for name, want := range map[string]string{
		"RuleKnown": "RuleKnown(s=&Shop{})",
		"RuleLocal": "RuleLocal(z=time.Local)",
	} {
		if r := results[name]; r.Status != Broken || r.Call() != want {
			t.Errorf("%s: %+v %+v, want %s", name, r, r.Failure, want)
		}
	}
	if r := results["RuleRange"]; r.Status != Passed || len(r.Zeroed) != 0 {
		t.Errorf("RuleRange: %+v %+v", r, r.Failure)
	}
	if r := results["RuleSameZone"]; r.Status != Broken {
		t.Errorf("RuleSameZone: %+v", r)
	}
	if r := results["RuleHour"]; r.Status != Broken || !strings.Contains(r.Call(), "time.FixedZone(") {
		t.Errorf("RuleHour: %+v %+v", r, r.Failure)
	} else if err := r.Save(dir); err != nil {
		t.Error(err)
	} else if out, _ := exec.Command("go", "-C", dir, "test", "./till").CombinedOutput(); !strings.Contains(string(out), "RuleHour is false") {
		t.Errorf("the saved test does not fail: %s", out)
	}
}
