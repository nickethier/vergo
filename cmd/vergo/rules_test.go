package main

import (
	"bytes"
	"os"
	"strings"
	"testing"
)

func TestRulesCommand(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	write := func(name, source string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	text := func(args ...string) string {
		t.Helper()
		var b bytes.Buffer
		if err := run(append([]string{"rules"}, args...), &b); err != nil {
			t.Fatal(err, b.String())
		}
		return b.String()
	}
	write("go.mod", "module example.org/pay\n\ngo 1.26\n")
	write("pay.go", "package pay\n")
	if out := text(); !strings.Contains(out, "No rules found") {
		t.Fatal(out)
	}
	write("pay_test.go", "package pay\n\nfunc RuleA(x uint64) bool { return x == x }\nfunc RuleB(x uint64) bool { return x == x }\n")
	for _, args := range [][]string{{"-run", "A", "./..."}, {"./...", "-run", "A"}} {
		if out := text(args...); !strings.Contains(out, "ready    RuleA(x uint64) bool") || strings.Contains(out, "RuleB") {
			t.Fatal(out)
		}
	}
	if out := text("-run", "Z"); !strings.Contains(out, "No rules match") {
		t.Fatal(out)
	}
	moduleJSON(t, "", "rules")
	moduleJSON(t, "invalid_arguments", "rules", "-run", "(")
	moduleJSON(t, "invalid_arguments", "rules", "pay.go")
	write("bad_test.go", "package pay\n\nfunc RuleBad(x int) int { return x }\n")
	moduleJSON(t, "invalid_rule", "rules")
	write("bad_test.go", "package pay\n\nfunc broken() int { return \"\" }\n")
	moduleJSON(t, "package_load_error", "rules")
}

func TestRulesListsEveryBlocker(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n",
		"pay.go": `package pay

var calls int

func Fee(x int) int {
	go println(x)
	calls = x
	return x
}
`,
		"pay_test.go": "package pay\n\nfunc RuleFee(x int) bool { return Fee(x) == x }\nfunc RuleSame(x int) bool { return x == x }\n",
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	for _, args := range [][]string{{"rules", "--all-blockers"}, {"scan", "--all-blockers", ".:Fee"}} {
		var b bytes.Buffer
		if err := run(args, &b); err != nil {
			t.Fatal(err, b.String())
		}
		out := b.String()
		if !strings.Contains(out, "1. pay.go:6:2: ") || !strings.Contains(out, "2. pay.go:7:2: ") || strings.Contains(out, "there can be more") || strings.Count(out, "Everything that blocks it") != 1 {
			t.Errorf("%v:\n%s", args, out)
		}
	}
	var b bytes.Buffer
	if err := run([]string{"rules"}, &b); err != nil || strings.Contains(b.String(), "Everything") {
		t.Fatal(err, b.String())
	}
	if err := run([]string{"rules", "--all-blockers", "--json"}, &b); err != nil || !strings.Contains(b.String(), `"blockers_complete":true`) {
		t.Fatal(err, b.String())
	}
}
