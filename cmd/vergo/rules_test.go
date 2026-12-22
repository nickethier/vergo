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
