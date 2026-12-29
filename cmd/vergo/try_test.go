package main

import (
	"bytes"
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/try"
)

func TestTryCommand(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	write := func(name, source string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/pay\n\ngo 1.26\n")
	write("pay.go", "package pay\n")
	moduleJSON(t, "", "try")
	write("pay_test.go", `package pay

func RuleGood(x uint8) bool      { return x == x }
func RuleBad(x, y uint64) bool   { return x+y >= x }
func RuleNarrow(x uint64) bool {
	if x/3 != 5 {
		return true
	}
	return x/3 == 5
}
func RuleRare(x uint64) bool {
	if x*7919 != 5 {
		return true
	}
	return x != 0
}
func RuleClosed(x uint64) bool {
	if x == x {
		return true
	}
	return x == 5
}
func RuleSkipped(x **uint8) bool  { return true }
`)
	moduleJSON(t, "", "try", "./...", "-run", "Good")
	moduleJSON(t, "rule_not_tried", "try", "-run", "Good|Skipped")
	moduleJSON(t, "invalid_arguments", "try", "-n", "0")

	var out bytes.Buffer
	if err := run([]string{"try", "-run", "Bad|Good"}, &out); err == nil {
		t.Fatal("broken rule passed")
	}
	for _, want := range []string{"passed   RuleGood", "broken   RuleBad", "RuleBad(x=1, y=18446744073709551615)", "y is the largest uint64\n", "= false", "-run '^RuleBad$' -save", "not that none exists"} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("missing %q in\n%s", want, &out)
		}
	}
	out.Reset()
	if err := run([]string{"try", "-run", "Good|Narrow|Closed"}, &out); err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"RuleGood (10000 inputs)\n", "RuleNarrow (10000 inputs, 9", "Only ", "went further. Most stopped at pay_test.go:7:10.", "2 passed, 1 barely tested, 0 broken, 0 not tried\n", "Barely tested means", "  barely tested  RuleClosed (10000 inputs, 10000 ended at an early return true)\n           The rest of the rule was never checked."} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("missing %q in\n%s", want, &out)
		}
	}
	var report tryReport
	if err := json.Unmarshal(moduleJSON(t, "rule_broken", "try", "-run", "Bad", "-save"), &report); err != nil {
		t.Fatal(err)
	}
	if len(report.Rules) != 1 || report.Rules[0].Failure == nil || report.Rules[0].Failure.Inputs[0].Name != "x" {
		t.Fatalf("%+v", report)
	}
	if _, err := os.Stat(report.Rules[0].Saved); err != nil {
		t.Fatal(err)
	}
	// Tools see the same word, and it is not a failure.
	if err := json.Unmarshal(moduleJSON(t, "", "try", "-run", "Rare|Good"), &report); err != nil {
		t.Fatal(err)
	}
	if len(report.Rules) != 2 || report.Rules[0].Status != try.Passed || report.Rules[1].Status != try.BarelyTested {
		t.Fatalf("%+v", report)
	}
	write("bad_test.go", "package pay\n\nfunc RuleWrong(x int) int { return x }\n")
	moduleJSON(t, "invalid_rule", "try")
}

func TestExtremeValue(t *testing.T) {
	for in, want := range map[string]string{
		"18446744073709551615": "the largest uint64", "18446744073709551614": "the largest uint64 minus 1",
		"-9223372036854775808": "the smallest int64", "2147483648": "the largest int32 plus 1",
		"7": "", "-1": "", "Quota{}": "",
	} {
		if got := (try.Input{Value: in}).Note(); got != want {
			t.Errorf("note for %s = %q, want %q", in, got, want)
		}
	}
}
