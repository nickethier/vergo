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

// Near has the constants that a rule reaches through functions, methods,
// interfaces and variables, also from an external test package.
func TestRuleConstants(t *testing.T) {
	dir := rulesModule(t, map[string]string{
		"key.go": `package pay

const colon = ':'

var limits = map[string]int{"gold": 700}

type Namer interface{ Name() string }
type Shop struct{}

func (Shop) Name() string { return "shop" }

func Key(n Namer, s string) string {
	if len(s) > limits["silver"] {
		return Key(n, "long")
	}
	return n.Name() + string(colon) + s
}
func Price(x float64) float64 { return x * 0.25 }
func Far() string             { return "far" }
`,
		"near_test.go": "package pay\n\nfunc RuleNear(s string) bool { return Key(Shop{}, s) != \"here\" }\n",
		"external_test.go": `package pay_test

import "example.org/pay"

func RuleExternal(s string, x float64) bool { return pay.Key(pay.Shop{}, s) != "" && pay.Price(x) <= x }
`,
	})
	report, constants, err := FindRules(dir, regexp.MustCompile("Near|External"))
	if err != nil || len(report.Rules) != 2 {
		t.Fatalf("%+v %v", report, err)
	}
	for _, r := range report.Rules {
		want := Constants{[]uint64{58, 700}, nil, []string{":", "gold", "here", "long", "shop", "silver"}}
		if r.Name == "RuleExternal" {
			want = Constants{want.Ints, []float64{0.25}, []string{"", ":", "gold", "long", "shop", "silver"}}
		}
		if !slices.Equal(r.Near.Ints, want.Ints) || !slices.Equal(r.Near.Floats, want.Floats) || !slices.Equal(r.Near.Strings, want.Strings) {
			t.Errorf("%s: %+v, want %+v", r.Name, r.Near, want)
		}
	}
	if all := constants["example.org/pay"]; !slices.Contains(all.Strings, "far") {
		t.Errorf("constants of the package: %+v", all)
	}

	// A package with only external tests still has the constants of its code.
	if err := os.Remove(filepath.Join(dir, "near_test.go")); err != nil {
		t.Fatal(err)
	}
	_, constants, err = FindRules(dir, regexp.MustCompile("External"))
	if err != nil || !slices.Contains(constants["example.org/pay"].Strings, "far") {
		t.Errorf("only external tests: %+v %v", constants["example.org/pay"], err)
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

// A rule can write to a list that it gets, unless another input can share its
// memory.
func TestRuleWritesInput(t *testing.T) {
	const put = `package pay

func Put(b []byte, i int) {
	if i >= 0 && i < len(b) {
		b[i] = 1
	}
}
`
	rule := func(name, inputs string) string {
		return "func Rule" + name + "(" + inputs + ") bool {\n\tPut(b, i)\n\treturn i < 0 || i >= len(b) || b[i] == 1\n}\n"
	}
	dir := rulesModule(t, map[string]string{"put.go": put, "put_test.go": "package pay\n\ntype Box struct{ Body []byte }\ntype Octet byte\n\n" +
		rule("Alone", "b []byte, i int") + rule("Text", "b []byte, i int, s string") + rule("Numbers", "b []byte, i int, xs []uint16") +
		rule("Two", "b, c []byte, i int") + rule("Any", "b []byte, i int, x any") + rule("Error", "b []byte, i int, err error") +
		rule("Pointer", "b []byte, i int, p *byte") + rule("Arrays", "b []byte, i int, xs [][2]byte") +
		rule("Nested", "b []byte, i int, xs map[string][]byte") + rule("Struct", "b []byte, i int, x Box") + rule("Named", "b []byte, i int, xs []Octet")})
	report, err := Rules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	ready := map[string]bool{"RuleAlone": true, "RuleText": true, "RuleNumbers": true}
	if len(report.Rules) != 11 {
		t.Fatalf("found %d rules", len(report.Rules))
	}
	for _, r := range report.Rules {
		if got := r.Status == RuleReady; got != ready[r.Name] {
			t.Errorf("%s: %s %+v", r.Name, r.Status, r.Issue)
		}
	}
}

func TestRuleInputDiscovery(t *testing.T) {
	dir := rulesModule(t, map[string]string{
		"other.go": `package pay
type Other interface{ Ignore() }
func RuleOutside(x Other) {}
`,
		"input_test.go": `package pay
type Store interface{ Get() int }
type Kind int32
const First Kind = 1
type Message struct{ K Kind }
func (*Message) ProtoMessage(){}
type Skip int32
const Second Skip = 2
type Ignored struct{ K Skip }
func (*Ignored) ProtoMessage(){}
func Rule(x Other, m Ignored) {}
func Ruleé(x Other, m Ignored) {}
func (Message) RuleMethod(x Other, m Ignored) {}
func RuleÉ(x Store, m Message) bool {return true}
func Rule_X(i int) bool {return true}
`,
	})
	report, _, err := FindRules(dir, nil)
	if err != nil || len(report.Rules) != 2 {
		t.Fatal(report, err)
	}
	report, _, err = FindRules(dir, regexp.MustCompile("^Rule_X$"))
	if err != nil || len(report.Rules) != 1 {
		t.Fatal(report, err)
	}
	h := report.Rules[0].Held
	if len(h.Fakes) != 1 || h.Fakes[0].Type != "Store" || len(h.Enums) != 1 || h.Enums[0].Type != "Kind" {
		t.Fatalf("unexpected held inputs: %+v", h)
	}
}

// The alias survives the sort. On two zeros the stores leave [2, 1], so
// using the order of the sorted slice after the writes would prove a lie.
func TestSortedAliasWrite(t *testing.T) {
	dir := rulesModule(t, map[string]string{"pay_test.go": `package pay

import (
	"math"
	"slices"
)

func Changed(xs []float64) []float64 {
	ys := slices.Clone(xs)
	alias := ys
	slices.Sort(ys)
	if len(alias) > 1 {
		alias[0] = 2
		alias[1] = 1
	}
	return ys
}

func RuleFalseAlias(xs []float64) bool {
	ys := Changed(xs)
	return len(ys) < 2 || math.IsNaN(ys[0]) || ys[0] <= ys[1]
}
`})
	report, err := Rules(dir, nil, "./...")
	if err != nil {
		t.Fatal(err)
	}
	if got := ruleSummary(report); !slices.Equal(got, []string{"pay.RuleFalseAlias blocked"}) {
		t.Fatalf("got %q", got)
	}
	if issue := report.Rules[0].Issue; !strings.Contains(issue.Message, "store to a slice that something else may read") {
		t.Fatalf("unexpected blocker: %+v", issue)
	}
}
