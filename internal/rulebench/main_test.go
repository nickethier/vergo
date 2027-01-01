package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// TestPinsMatchRules checks that every rule of the service is listed, without Lean.
func TestPinsMatchRules(t *testing.T) {
	t.Chdir("../..")
	for name, value := range buildContext {
		t.Setenv(name, value)
	}
	pins, err := readPins(pinFile)
	if err != nil {
		t.Fatal(err)
	}
	found, err := core.Rules(serviceDir, nil, "./...")
	if err != nil {
		t.Fatal(err)
	}
	listed := map[string]bool{}
	for _, p := range pins {
		listed[p.Name] = true
	}
	for _, r := range found.Rules {
		if !listed[r.Name] {
			t.Errorf("%s is in %s but not in %s", r.Name, serviceDir, pinFile)
		}
		delete(listed, r.Name)
	}
	for name := range listed {
		t.Errorf("%s is in %s but not in %s", name, pinFile, serviceDir)
	}
}

func TestReadPins(t *testing.T) {
	const a, b = "  - {name: RuleA, topic: t}\n", "  - {name: RuleB, topic: t}\n"
	for rules, want := range map[string]string{
		a + b: "", b + a: "must come before", a + a: "repeated",
		"  - {name: RuleA}\n": "missing", "  - {name: RuleA, topic: t, note: x}\n": "note",
	} {
		name := filepath.Join(t.TempDir(), "rules.yaml")
		if err := os.WriteFile(name, []byte("rules:\n"+rules), 0o644); err != nil {
			t.Fatal(err)
		}
		_, err := readPins(name)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Errorf("%q: got %v, want %q", rules, err, want)
		}
	}
}

func TestRegressions(t *testing.T) {
	rule := func(name, topic, status string) result {
		return result{pin: pin{Name: name, Topic: topic}, status: status, reason: "why"}
	}
	previous := render([]result{
		rule("RuleLost", "b", proved), rule("RuleStuck", "a", broken), rule("RuleKept", "b", proved),
		rule("RuleGained", "a", unproved), rule("RuleHard", "a", blocked), rule("RuleRemoved", "a", proved),
	}, "go1")
	if strings.Index(previous, "`RuleStuck` |") > strings.Index(previous, "`RuleKept` |") {
		t.Error("rules are not grouped by topic")
	}
	now := []result{
		rule("RuleLost", "b", unproved), rule("RuleStuck", "a", blocked), rule("RuleKept", "b", proved),
		rule("RuleGained", "a", proved), rule("RuleHard", "a", unproved), rule("RuleNew", "a", unproved),
	}
	err := regressions(previous, now)
	want := "RuleLost was proved and is now unproved: why\nRuleStuck was broken and is now blocked: why"
	if err == nil || err.Error() != want {
		t.Errorf("got %v, want %s", err, want)
	}
	if err := regressions("", now); err != nil {
		t.Errorf("a first page has nothing to compare with: %v", err)
	}
}

// The page is for every rule on linux/amd64, so only -native can leave some out.
func TestFlags(t *testing.T) {
	for _, test := range []struct {
		write  bool
		since  string
		native bool
		only   string
	}{{true, "", true, ""}, {false, "v1.0.0", true, ""}, {true, "", false, "A"}, {false, "", false, "A"}} {
		if err := run(test.write, test.since, test.native, test.only, ""); err == nil || !strings.Contains(err.Error(), "exclude") {
			t.Errorf("%+v: got %v", test, err)
		}
	}
	if err := run(false, "", true, "(", ""); err == nil || !strings.Contains(err.Error(), "missing closing") {
		t.Errorf("got %v for a bad expression", err)
	}
}

func TestExpected(t *testing.T) {
	results := []result{
		{pin: pin{Name: "RuleRefused", ARM64: "one rounding"}, status: blocked},
		{pin: pin{Name: "RuleUnproved", ARM64: "one rounding"}, status: unproved},
		{pin: pin{Name: "RuleLost"}, status: blocked},
	}
	for arch, want := range map[string]int{"arm64": 2, "amd64": 3} {
		if got := expected(results, arch); len(got) != want {
			t.Errorf("%s: %d rules are compared, want %d", arch, len(got), want)
		}
	}
}

func TestLost(t *testing.T) {
	results := []result{
		{pin: pin{Name: "RuleKept"}, status: proved},
		{pin: pin{Name: "RuleLost"}, status: unproved, reason: "why"},
		{pin: pin{Name: "RuleHard"}, status: unproved},
		{pin: pin{Name: "RuleWrong", False: "it wraps"}, status: unproved},
		{pin: pin{Name: "RuleStuck", False: "it wraps"}, status: blocked, reason: "no maps"},
		{pin: pin{Name: "RuleGivenUp", Lost: "the old proof was wrong"}, status: blocked},
	}
	if got, want := strings.Join(unsettled(results), " "), "RuleLost RuleHard RuleWrong RuleStuck"; got != want {
		t.Errorf("unsettled rules are %s, want %s", got, want)
	}
	before := []verdict{{Name: "RuleLost", Status: proved}, {Name: "RuleHard", Status: unproved}, {Name: "RuleWrong", Status: proved}, {Name: "RuleStuck", Status: broken}}
	err := lost("v1.0.0", before, results)
	want := "RuleLost was proved in v1.0.0 and is now unproved: why\nRuleStuck was broken in v1.0.0 and is now blocked: no maps"
	if err == nil || err.Error() != want {
		t.Errorf("got %v, want %s", err, want)
	}
	if err := lost("v1.0.0", nil, results); err != nil {
		t.Error(err)
	}
}

func TestCombine(t *testing.T) {
	holds, wrong := pin{Name: "RuleA", Topic: "t"}, pin{Name: "RuleA", Topic: "t", False: "it wraps"}
	ready := core.Rule{Name: "RuleA", Status: core.RuleReady}
	stuck := core.Rule{Name: "RuleA", Status: core.RuleBlocked, Issue: &core.DiscoveryIssue{Message: "no maps"}}
	for _, test := range []struct {
		name    string
		pin     pin
		rule    core.Rule
		status  string
		code    string
		want    string
		problem string
	}{
		{"proved", holds, ready, "proved", "", proved, ""},
		{"broken", wrong, ready, "broken", "", broken, ""},
		{"a blocked rule can be broken", wrong, stuck, "broken", "", broken, ""},
		{"unproved", holds, ready, "not_proved", "no_automatic_proof", unproved, ""},
		{"blocked", holds, stuck, "not_proved", "unsupported_operation", blocked, ""},
		{"false rule proved", wrong, ready, "proved", "", "", "UNSOUND"},
		{"true rule broken", holds, ready, "broken", "", "", "has a failing input"},
		{"checker failed", holds, ready, "not_proved", "check_error", "", "RuleA"},
	} {
		t.Run(test.name, func(t *testing.T) {
			v := verdict{Name: "RuleA", Status: test.status}
			v.Reason.Code = test.code
			got, err := combine([]pin{test.pin}, []core.Rule{test.rule}, []verdict{v})
			if test.problem != "" {
				if err == nil || !strings.Contains(err.Error(), test.problem) {
					t.Fatalf("got %v, want an error with %q", err, test.problem)
				}
				return
			}
			if err != nil || got[0].status != test.want {
				t.Fatalf("got %+v, %v, want %s", got, err, test.want)
			}
		})
	}
	if _, err := combine([]pin{holds}, nil, nil); err == nil {
		t.Error("a listed rule that does not exist must fail")
	}
}

func TestPartsHaveEveryRuleOnce(t *testing.T) {
	pins := []pin{{Name: "RuleA"}, {Name: "RuleAB"}, {Name: "RuleB"}, {Name: "RuleC"}, {Name: "RuleD"}}
	seen := map[string]int{}
	for _, part := range []string{"1/3", "2/3", "3/3"} {
		expression, err := partOf(pins, part)
		if err != nil {
			t.Fatal(err)
		}
		for _, p := range pins {
			if regexp.MustCompile(expression).MatchString(p.Name) {
				seen[p.Name]++
			}
		}
	}
	for _, p := range pins {
		if seen[p.Name] != 1 {
			t.Errorf("%s is in %d parts", p.Name, seen[p.Name])
		}
	}
	for _, part := range []string{"0/3", "4/3", "1/6", "1", "1/3x", "-1/3"} {
		if _, err := partOf(pins, part); err == nil {
			t.Errorf("no error for part %q", part)
		}
	}
}

func TestNativePart(t *testing.T) {
	t.Chdir("../..")
	if err := run(false, "", true, "", "0/3"); err == nil || !strings.Contains(err.Error(), "0/3") {
		t.Fatalf("expected native part validation, got %v", err)
	}
	for _, native := range []bool{true, false} {
		only := ""
		if native {
			only = "^RuleA"
		}
		if err := run(false, "", native, only, "1/3"); err == nil || !strings.Contains(err.Error(), "-part needs") {
			t.Fatalf("unexpected selection error %v", err)
		}
	}
}
