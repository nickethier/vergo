package main

import (
	"encoding/json"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Protobuf checks a message's run-time type against reflect.TypeOf before
// ranging over its fields. This is the comparison without generated code.
func TestRuleReflectType(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	writeDiscoveryFixture(t, ".", map[string]string{
		"go.mod": "module example.org/check\n\ngo 1.26\n",
		"message.go": `package check

import "reflect"

type Message struct{ t reflect.Type }

func (m *Message) Range(visit func() bool) bool {
	if m.t != reflect.TypeOf(m) {
		return false
	}
	return visit()
}

func Validate(m *Message) bool { return m != nil && m.Range(func() bool { return true }) }

func Update(m *Message, commit bool) *Message {
	n := new(Message)
	m.Range(func() bool { *n = *m; return commit })
	if !commit {
		return m
	}
	return n
}

func Same(x int) bool { return reflect.TypeOf(x) == reflect.TypeOf(0) }
`,
		"message_test.go": `package check

func RuleValidate(m *Message) bool { return !Validate(m) || m != nil }
func RuleUpdate(m *Message, b bool) bool { return m == nil || Update(m, b) != nil }
func RuleSame(x int) bool { return Same(x) }
`,
	})
	var rules core.RuleReport
	if err := json.Unmarshal(moduleJSON(t, "", "rules"), &rules); err != nil {
		t.Fatal(err)
	}
	if len(rules.Rules) != 3 {
		t.Fatalf("expected three rules, got %d", len(rules.Rules))
	}
	for _, r := range rules.Rules {
		if r.Name == "RuleSame" {
			if r.Status != core.RuleReady {
				t.Errorf("known types: %s, %+v", r.Status, r.Issue)
			}
		} else if r.Status != core.RuleBlocked || r.Issue == nil || !strings.Contains(r.Issue.Message, "reflect.Type") {
			t.Errorf("%s: %s, %+v", r.Name, r.Status, r.Issue)
		}
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return
	}
	var report provedReport
	if err := json.Unmarshal(moduleJSON(t, "rule_not_proved", "verify", "-run", "^Rule(Validate|Update)$"), &report); err != nil {
		t.Fatal(err)
	}
	if len(report.Rules) != 2 {
		t.Fatalf("expected two blocked rules, got %d", len(report.Rules))
	}
	for _, r := range report.Rules {
		if r.Status != ruleBlocked || r.Reason == nil || !strings.Contains(r.Reason.Message, "reflect.Type") {
			t.Errorf("%s: %s, %+v", r.Name, r.Status, r.Reason)
		}
	}
}
