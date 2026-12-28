package core

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// Each comment "// N" marks the line of a blocker of the function around it, or
// of one that it calls. Blockers in the library belong to the line of the call.
const everyBlockerFixture = `package p

import (
	"context"
	"os"
)

var hits int

func helper(xs []string, i int) string {
	hits++ // helper
	go println("x") // helper
	if i < len(xs) {
		return xs[i]
	}
	return ""
}

func Several(x int, c chan int) int { // Several
	hits = x // Several
	y := <-c
	defer func() { hits = 0 }() // Several
	return x + y
}

func Calls(xs []string, i int) string {
	name := os.Getenv("NAME") // Calls
	return name + helper(xs, i)
}

func Waits(ctx context.Context, x int) int {
	select {
	case <-ctx.Done(): // Waits
		hits = 1 // Waits
	default:
	}
	for x > 0 {
		x--
	}
	return x
}

func Makes(x int) chan int { // Makes
	hits = x // Makes
	return nil
}

type Box struct{ n int }

func (b *Box) Fill(c chan int, n int) { // Box.Fill
	b.n = n
	hits = n // Box.Fill
}

func Fine(x int) int { return x + 1 }
`

const everyBlockerRules = `package p

import "testing"

func RuleCalls(xs []string, i int) bool { return Calls(xs, i) != "" }
func RuleFine(x int) bool               { return Fine(x) == x+1 }

func TestNothing(t *testing.T) {}
`

func writeModule(t *testing.T, files map[string]string) string {
	t.Helper()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	dir := t.TempDir()
	files["go.mod"] = "module example.com/p\n\ngo 1.26\n"
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// markedLines returns the lines of the fixture that end in one of the marks.
func markedLines(marks ...string) (lines []int) {
	for i, line := range strings.Split(everyBlockerFixture, "\n") {
		if _, mark, ok := strings.Cut(line, "// "); ok && slices.Contains(marks, mark) {
			lines = append(lines, i+1)
		}
	}
	return lines
}

func blockerLines(list []Blocker) (lines []int) {
	for _, b := range list {
		if b.Location != nil {
			lines = append(lines, b.Location.Line)
		}
	}
	slices.Sort(lines)
	return slices.Compact(lines)
}

func TestEveryBlocker(t *testing.T) {
	dir := writeModule(t, map[string]string{"p.go": everyBlockerFixture, "p_test.go": everyBlockerRules})
	cfg := packageConfig(dir)
	cfg.Mode = packages.LoadAllSyntax
	ps, err := loadPackages(&cfg, ".")
	if err != nil || len(ps) != 1 {
		t.Fatal(err, len(ps))
	}
	b := newBlockerSearch(cfg)
	for _, tc := range []struct {
		selector string
		marks    []string
	}{
		{"Several", []string{"Several"}},
		{"Calls", []string{"Calls", "helper"}},
		{"Waits", []string{"Waits"}},
		{"Makes", []string{"Makes"}},
		{"Box.Fill", []string{"Box.Fill"}},
		{"Fine", nil},
		// The searches before this one must not leave a change behind.
		{"Several", []string{"Several"}},
	} {
		decl := functionDeclaration(ps[0], tc.selector)
		if decl == nil {
			t.Fatalf("missing %s", tc.selector)
		}
		list, complete := b.list(ps[0], decl, false)
		if got, want := blockerLines(list), markedLines(tc.marks...); !slices.Equal(got, want) || !complete {
			t.Errorf("%s: blockers on lines %v, complete %t, want lines %v", tc.selector, got, complete, want)
			for _, b := range list {
				t.Logf("  %+v %s", b.Location, b.Message)
			}
		}
		for _, b := range list {
			if b.Message == "" || b.Fix == "" || strings.Contains(b.Message, "hole") {
				t.Errorf("%s: unclear blocker %+v", tc.selector, b)
			}
		}
	}
}

func TestRuleBlockers(t *testing.T) {
	dir := writeModule(t, map[string]string{"p.go": everyBlockerFixture, "p_test.go": everyBlockerRules})
	report, err := RuleBlockers(dir, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	plain, err := Rules(dir, nil, ".")
	if err != nil || len(plain.Rules) != 2 || len(report.Rules) != 2 {
		t.Fatal(err, plain, report)
	}
	for i, rule := range report.Rules {
		if rule.Status != plain.Rules[i].Status || (rule.Issue == nil) != (plain.Rules[i].Issue == nil) || rule.Issue != nil && rule.Issue.Message != plain.Rules[i].Issue.Message {
			t.Errorf("%s: listing blockers changed the result", rule.Name)
		}
		switch rule.Name {
		case "RuleCalls":
			if got, want := blockerLines(rule.Blockers), markedLines("Calls", "helper"); !slices.Equal(got, want) || !rule.Complete {
				t.Errorf("RuleCalls: blockers on lines %v, complete %t, want lines %v: %+v", got, rule.Complete, want, rule.Blockers)
			}
		case "RuleFine":
			if rule.Status != RuleReady || rule.Blockers != nil {
				t.Errorf("RuleFine: %+v", rule)
			}
		}
	}
}
