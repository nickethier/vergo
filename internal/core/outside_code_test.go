package core_test

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The rules in testdata/outsidecode hand something to code from outside. A
// comment above a rule has the reason why Vergo refuses it.
func TestOutsideCode(t *testing.T) {
	report, err := core.Rules(".", nil, "./testdata/outsidecode")
	if err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile("testdata/outsidecode/rules_test.go")
	if err != nil {
		t.Fatal(err)
	}
	refused := map[string]string{}
	for _, m := range regexp.MustCompile(`(?m)^// Refused: (.*)\nfunc (\w+)`).FindAllStringSubmatch(string(source), -1) {
		refused[m[2]] = m[1]
	}
	if len(report.Rules) < 20 {
		t.Fatalf("only %d rules", len(report.Rules))
	}
	for _, r := range report.Rules {
		want, blocked := refused[r.Name]
		if blocked != (r.Status == core.RuleBlocked) {
			t.Errorf("%s is %s: %v", r.Name, r.Status, r.Issue)
		} else if blocked && !strings.Contains(r.Issue.Message, want) {
			t.Errorf("%s: %s", r.Name, r.Issue.Message)
		} else if blocked && strings.Contains(r.Issue.Message, "·") {
			t.Errorf("%s shows a name that is not in the code: %s", r.Name, r.Issue.Message)
		}
	}
}

// Reports name an assumption only where a proof needs it.
func TestOutsideCodeAssumptions(t *testing.T) {
	const calls, contexts, digests = "get a function from the checked code", "Every context.Context behaves", "SHA-256"
	for name, want := range map[string]string{
		"Batches": "", "Update": calls, "Positive": calls, "Wait": contexts, "Key": digests,
	} {
		p := evalLoad(t, ".", "./testdata/outsidecode", name)
		var all strings.Builder
		for _, text := range core.ModelAssumptions([]*core.Program{p}) {
			all.WriteString(text + "\n")
		}
		for _, text := range []string{calls, contexts, digests} {
			if got := strings.Contains(all.String(), text); got != (text == want) {
				t.Errorf("%s: %q is there: %v", name, text, got)
			}
		}
	}
}
