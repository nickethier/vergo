package core

import (
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

func rulesModule(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	files["go.mod"] = "module example.org/pay\n\ngo 1.26\n"
	files["pay.go"] = `package pay

func CanRefund(paid, refunded, req uint64) bool { return refunded <= paid && req <= paid-refunded }

func RuleSet() string { return "outside a test file" }
`
	for name, source := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func ruleSummary(report RuleReport) []string {
	var got []string
	for _, r := range report.Rules {
		got = append(got, strings.TrimPrefix(r.Package, "example.org/")+"."+r.Name+" "+r.Status)
		if (r.Issue == nil) != (r.Status == RuleReady) {
			got = append(got, "issue does not match status")
		}
	}
	return got
}

func TestRules(t *testing.T) {
	dir := rulesModule(t, map[string]string{
		"pay_test.go": `package pay

type T struct{}

func RuleCanRefund(paid, refunded, req uint64) bool {
	return refunded > paid || !CanRefund(paid, refunded, req) || req <= paid-refunded
}
func RuleComplex(x complex128) bool { return x == x }
func RuleTwo(x int) (bool, error)   { return true, nil }
func RuleNone() bool                { return true }
func RuleGeneric[T any](x T) bool   { return true }
func RuleVariadic(x ...int) bool    { return true }
func Ruler(x int) int               { return x }
func Rule(x int) int                { return x }
func (T) RuleMethod(x int) int      { return x }
`,
		"external_test.go": `package pay_test

import "example.org/pay"

func RuleExternal(paid, refunded, req uint64) bool {
	return refunded > paid || !pay.CanRefund(paid, refunded, req) || req <= paid-refunded
}
`,
		"plain/plain.go": "package plain\n",
	})
	report, err := Rules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := []string{
		"pay.RuleCanRefund ready", "pay.RuleComplex blocked", "pay.RuleTwo invalid", "pay.RuleNone invalid",
		"pay.RuleGeneric invalid", "pay.RuleVariadic invalid", "pay_test.RuleExternal ready",
	}
	if got := ruleSummary(report); !slices.Equal(got, want) {
		t.Fatalf("got %q\nwant %q", got, want)
	}
	if at := report.Rules[0].Location; at.File != "pay_test.go" || at.Line != 5 {
		t.Fatalf("location %+v", at)
	}

	report, err = Rules(dir, regexp.MustCompile("Refund|Ext"), "./...")
	if got := ruleSummary(report); err != nil || !slices.Equal(got, []string{"pay.RuleCanRefund ready", "pay_test.RuleExternal ready"}) {
		t.Fatalf("filtered: %q %v", got, err)
	}
	report, err = Rules(dir, nil, "./plain")
	if err != nil || report.Rules == nil || len(report.Rules) != 0 {
		t.Fatalf("no rules: %+v %v", report, err)
	}
}

func TestRulesLoadErrors(t *testing.T) {
	dir := rulesModule(t, map[string]string{"pay_test.go": "package pay\n\nfunc broken() int { return \"\" }\n"})
	report, err := Rules(dir, nil)
	if err == nil || len(report.Errors) == 0 || !strings.Contains(report.Errors[0].NextAction, "go vet") {
		t.Fatalf("broken test file: %+v %v", report, err)
	}
	if _, err := Rules(dir, nil, "./missing"); err == nil {
		t.Fatal("missing package accepted")
	}
}

func TestHeldErrors(t *testing.T) {
	dir := rulesModule(t, map[string]string{
		"codes/codes.go": "package codes\n\nimport \"errors\"\n\nvar ErrOld, errOwn = errors.New(\"old\"), errors.New(\"own\")\n\nfunc Own() error { return errOwn }\n",
		"fail.go": `package pay

import (
	"errors"
	"io"
	"io/fs"

	"example.org/pay/codes"
)

var ErrGone, errBusy = errors.New("gone"), codes.Own()
var count int

type Late struct{}

func (Late) Error() string { return "late" }

func class(err error) bool {
	var path *fs.PathError
	local := io.EOF
	_, late := errors.AsType[Late](err)
	return errors.As(err, &path) || late || err == local || err == codes.ErrOld
}
`,
		"pay_test.go":      "package pay\n\nfunc RuleIn(err error) bool { return class(err) }\n",
		"external_test.go": "package pay_test\n\nfunc RuleOut(err error) bool { return err == nil }\n",
	})
	report, _, err := FindRules(dir, nil)
	if err != nil || len(report.Rules) != 2 {
		t.Fatalf("%+v %v", report, err)
	}
	for i, want := range [][]string{
		{"example.org/pay ErrGone", "example.org/pay errBusy", "example.org/pay/codes ErrOld", "io EOF"},
		{"example.org/pay ErrGone", "example.org/pay/codes ErrOld", "io EOF"},
	} {
		held := report.Rules[i].Held
		var got []string
		for _, e := range held.Errors {
			got = append(got, e.Path+" "+e.Name)
			if source := strings.TrimPrefix(held.Imports[e.Path]+"."+e.Name, "."); e.Source != source {
				t.Errorf("source %s, want %s", e.Source, source)
			}
		}
		slices.Sort(got)
		if !slices.Equal(got, want) {
			t.Errorf("%s: got %q, want %q", report.Rules[i].Name, got, want)
		}
		if len(held.LookedFor) != 2 || !strings.HasSuffix(held.LookedFor[0], "PathError") && !strings.HasSuffix(held.LookedFor[1], "PathError") {
			t.Errorf("types: %q", held.LookedFor)
		}
	}
}
