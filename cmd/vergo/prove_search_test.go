package main

import (
	"os/exec"
	"strings"
	"testing"
)

const searchSource = `package pay

import "strings"

func HasNewline(s string) bool { return strings.Contains(s, "\n") }
func Lines(s string) int       { return strings.Count(s, "\n") }
func Key(s string) string      { k, _, _ := strings.Cut(s, "="); return k }
`

const searchTests = `package pay

import "strings"

func RuleLines(s string) bool      { return Lines(s) >= 0 && Lines(s) <= len(s) }
func RuleNoLines(s string) bool    { return HasNewline(s) == (Lines(s) > 0) }
func RuleKeyClean(s string) bool   { return !strings.Contains(Key(s), "=") }
func RuleKeyLength(s string) bool  { return len(Key(s)) <= len(s) }
func RuleKeyAgain(s string) bool   { return Key(Key(s)) == Key(s) }
func RuleIndexByte(s string) bool  { return HasNewline(s) == (strings.IndexByte(s, '\n') >= 0) }
func RuleCutLengths(s string) bool {
	a, b, ok := strings.Cut(s, "=")
	return !ok || len(a)+len(b)+1 == len(s)
}

func RuleFalseLines(s string) bool     { return Lines(s) < len(s) }
func RuleFalseFirst(s string) bool     { return strings.Index(s, "=") <= strings.Index(s, ",") }
`

func TestSearchRules(t *testing.T) {
	proveRules(t, searchSource, searchTests, 9)
}

const textSource = `package pay

import "strings"

func Absolute(s string) bool { return strings.Contains(s, "://") }
func Scheme(s string) string { a, _, _ := strings.Cut(s, "://"); return a }
func SchemeOr(s string) string {
	if a, _, ok := strings.Cut(s, "://"); ok {
		return a
	}
	return "https"
}
`

const textTests = `package pay

import "strings"

func RuleAbsoluteLong(s string) bool { return !Absolute(s) || len(s) >= 3 }
func RuleSchemeClean(s string) bool  { return !strings.Contains(Scheme(s), "://") }
func RuleSchemeOrClean(s string) bool { return !strings.Contains(SchemeOr(s), "://") }
func RuleSchemeShort(s string) bool  { return len(Scheme(s)) <= len(s) }
func RuleSchemeAgain(s string) bool  { return Scheme(Scheme(s)) == Scheme(s) }
func RuleSchemeWhole(s string) bool  { return Absolute(s) || Scheme(s) == s }
func RuleSchemeCut(s string) bool {
	a, b, ok := strings.Cut(s, "://")
	return !ok || len(a)+len(b)+3 == len(s)
}
func RuleBothKinds(s string) bool { return strings.Index(s, "ab") < len(s) || strings.IndexByte(s, 'x') < len(s) || s == "" }

func RuleFalseShort(s string) bool { return len(Scheme(s)) < len(s) }
func RuleFalseOrder(s string) bool { return strings.Index(s, "ab") <= strings.Index(s, "cd") }
`

func TestTextSearchRules(t *testing.T) {
	proveRules(t, textSource, textTests, 10)
}

// The report says in words which Go code Vergo trusts instead of translating.
func TestTrustedCodeIsReported(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n",
		"pay.go": `package pay

import (
	"fmt"
	"strconv"
	"strings"
)

func Absolute(s string) bool   { return strings.Contains(s, "://") }
func HasNewline(s string) bool { return strings.IndexByte(s, '\n') >= 0 }
func On(s string) (bool, error) {
	on, err := strconv.ParseBool(s)
	if err != nil {
		return false, fmt.Errorf("flag: %w", err)
	}
	return on, nil
}
func Level(n int) int {
	if n < 0 {
		panic(fmt.Sprintf("bad level %d", n))
	}
	return n
}
func Label(id int) string { return fmt.Sprintf("order-%d", id) }
`,
		"pay_test.go": `package pay

func RuleAbsolute(s string) bool { return !Absolute(s) || len(s) >= 3 }
func RuleNewline(s string) bool  { return !HasNewline(s) || s != "" }
func RuleOn(s string) bool       { on, err := On(s); return err == nil || !on }
func RuleLevel(n int) bool       { return n < 0 || Level(n) == n }
func RuleLabel(id int) bool      { return Label(id) != "" }
`,
	} {
		writeModuleFile(t, root, name, source)
	}
	_, text, err := verifyRules(root, []string{"./..."}, nil)
	if err != nil {
		t.Fatalf("%v\n%s", err, text)
	}
	for _, want := range []string{
		"Assumes: strings.Index returns the first position of a text",
		"Assumes: Go's searches for one byte in a string return",
		"Assumes: fmt.Errorf returns a non-nil error",
		"Assumes: fmt.Sprintf returns and changes nothing",
		"Assumes: fmt.Sprintf returns the format with every",
		"Assumes: The Error method of strconv.NumError always returns",
	} {
		if strings.Count(text, want) != 1 {
			t.Errorf("the report does not say once %q\n%s", want, text)
		}
	}
}
