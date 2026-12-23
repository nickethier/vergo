package main

import (
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// TestReportIsCurrent checks everything on the page that does not need Lean.
func TestReportIsCurrent(t *testing.T) {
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
	page, err := os.ReadFile(reportFile)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != len(pins) {
		t.Errorf("%s has %d rules, but %s lists %d", serviceDir, len(found.Rules), pinFile, len(pins))
	}
	models := map[string]string{}
	for _, r := range found.Rules {
		models[r.Name] = r.Status
	}
	for _, p := range pins {
		_, row, ok := strings.Cut(string(page), "\n| `"+p.Name+"` | "+p.Topic+" | ")
		status, _, _ := strings.Cut(row, " |")
		if !ok || (status == blocked) != (models[p.Name] == core.RuleBlocked) {
			t.Errorf("%s is %q in %s, but vergo rules says %q. Run go run ./internal/rulebench -write", p.Name, status, reportFile, models[p.Name])
		}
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
