package core

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const suggestSource = `package shop

import (
	"errors"
	"time"

	"example.com/shop/level"
)

type Status string

const (
	Pending Status = "pending"
	Paid    Status = "paid"
)

type Flag int

const (
	A Flag = 1 << iota
	B
	C
)

type Quota struct{ Used, Limit uint64 }

type Hidden struct{ at *int; n int }

func CanMove(from, to Status) bool { return from == Pending && to == Paid }
func ValidPort(p int) error {
	if p < 1 || p > 65535 {
		return errors.New("out of range")
	}
	return nil
}
func Discount(cents, percent int64) int64 { return cents - cents*percent/100 }
func Abs(n int64) int64 {
	if n < 0 {
		return -n
	}
	return n
}
func compareIDs(a, b uint64) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}
func (q Quota) Take(n uint64) (Quota, bool) {
	if n > q.Limit-q.Used {
		return q, false
	}
	return Quota{q.Used + n, q.Limit}, true
}
func Split(total, parts int) (each int, ok bool) {
	if parts == 0 {
		return 0, false
	}
	return total / parts, true
}
func FromLevel(l level.Level) Status {
	if l == level.High {
		return Paid
	}
	return Pending
}
func Wait(tries int, wait time.Duration) time.Duration { return wait * time.Duration(tries) }
func HasFlag(f Flag) bool                              { return f&A != 0 }
func isDigit(r rune) bool                              { return r >= '0' && r <= '9' }

// A parameter may hide the function or a type.
func Shadow(Shadow int, Status Status) int { return Shadow + len(Status) }

// vergo try cannot make at, and leaves it at nil.
func (h *Hidden) Grow(n int) int     { h.n += n; return h.n }

func Half(x float64) bool { return x > 0.5 }
func At(xs []uint64, i int) uint64 {
	if i < 0 || i >= len(xs) {
		return 0
	}
	return xs[i]
}
func Words(names []string) int {
	n := 0
	for range names {
		n++
	}
	return n
}

// None of these get a rule. The first two panic for short inputs.
func First(s string) byte            { return s[0] }
func IsHex(s string) bool            { return s[0] == '0' && s[1] == 'x' }
func Late(t time.Time, n int) bool   { return t.Nanosecond() > n }
func (q Quota) Limited() uint64      { return q.Limit }
func Real(x complex128) bool         { return real(x) > 0.5 }
func Zero[T comparable](x, y T) bool { return x == y }

func CanSplit(n int, weights ...int) bool { return n > 0 && len(weights) < n }
`

func suggestModule(t *testing.T, files map[string]string) string {
	t.Helper()
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	files["go.mod"] = "module example.com/shop\n\ngo 1.26\n"
	for name, source := range files {
		file := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func suggest(t *testing.T, root string, limit int) Suggestions {
	t.Helper()
	report, err := Discover(root)
	if err != nil {
		t.Fatal(err)
	}
	s, err := Suggest(root, report, limit)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

const levelSource = "package level\n\ntype Level int\n\nconst (\n\tLow Level = iota\n\tHigh\n)\n"

// Every suggestion must be a rule that Rules reports as ready.
func TestSuggestedRulesAreReady(t *testing.T) {
	root := suggestModule(t, map[string]string{"shop.go": suggestSource, "level/level.go": levelSource})
	s := suggest(t, root, 100)
	names := map[string]string{}
	for i, r := range slices.Concat(s.Rules, s.Others) {
		names[r.Name] = r.Source
		var text strings.Builder
		text.WriteString("package shop\n")
		for _, name := range r.Imports {
			fmt.Fprintf(&text, "import %q\n", name)
		}
		if err := os.WriteFile(filepath.Join(root, fmt.Sprintf("rule%d_test.go", i)), []byte(text.String()+r.Source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for name, part := range map[string]string{
		"RuleCanMoveRejectsUnknownFrom":      "case Pending, Paid:",
		"RuleValidPortRejectsZeroP":          "return p != 0 || ValidPort(p) != nil",
		"RuleDiscountNotNegative":            "if cents < 0 || percent < 0 {",
		"RuleAbsNotNegative":                 "return Abs(n) >= 0",
		"RuleCompareIDsAntisymmetric":        "compareIDs(a, b) == -compareIDs(b, a)",
		"RuleQuotaTakeFailureChangesNothing": "ok || result == q",
		"RuleSplitNeverPanics":               "Split(total, parts)",
		"RuleFromLevelReturnsDeclaredValue":  "l level.Level",
		"RuleWaitNotNegative":                "wait time.Duration",
		"RuleCanSplitRejectsZeroN":           "CanSplit(n, weights...)",
		"RuleIsDigitRejectsZeroR":            "!isDigit(r)",
		"RuleHalfRejectsZeroX":               "return x != 0 || !Half(x)",
		"RuleAtNeverPanics":                  "bool {\n\tAt(xs, i)\n\treturn true",
		"RuleWordsNotNegative":               "return Words(names) >= 0",
	} {
		if !strings.Contains(names[name], part) {
			t.Errorf("%s: missing %q in %q", name, part, names[name])
		}
	}
	for _, r := range slices.Concat(s.Rules, s.Others) {
		if slices.Contains([]string{"First", "IsHex", "Quota.Limited", "Real", "Late", "Zero"}, r.Selector) {
			t.Errorf("unexpected suggestion for %s", r.Selector)
		}
	}
	if !slices.ContainsFunc(slices.Concat(s.Rules, s.Others), func(r SuggestedRule) bool { return r.Selector == "Hidden.Grow" }) {
		t.Error("no suggestion for Hidden.Grow")
	}
	if !slices.ContainsFunc(s.Others, func(r SuggestedRule) bool { return r.Selector == "isDigit" }) {
		t.Error("isDigit is only a weak candidate")
	}
	report, err := Rules(root, nil)
	if err != nil {
		t.Fatal(err, report.Errors)
	}
	if len(report.Rules) != len(names) {
		t.Errorf("suggested %d rules, found %d", len(names), len(report.Rules))
	}
	for _, r := range report.Rules {
		if r.Status != RuleReady {
			t.Errorf("%s is %s: %+v", r.Name, r.Status, r.Issue)
		}
	}
	// With those rules in place there is nothing left to suggest for the
	// functions they call.
	again := suggest(t, root, 100)
	if again.Covered != len(names) {
		t.Errorf("%d functions covered by %d rules", again.Covered, len(names))
	}
	for _, r := range again.Rules {
		if _, ok := names[r.Name]; ok {
			t.Errorf("%s suggested again", r.Name)
		}
	}
}

func TestSuggestLimitAndBrokenTests(t *testing.T) {
	root := suggestModule(t, map[string]string{"shop.go": suggestSource, "level/level.go": levelSource})
	if s := suggest(t, root, 2); len(s.Rules) != 2 {
		t.Fatalf("%d rules", len(s.Rules))
	}
	if err := os.WriteFile(filepath.Join(root, "bad_test.go"), []byte("package shop\n\nvar _ = undefined\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	s := suggest(t, root, 2)
	if len(s.Rules) != 0 || !slices.Equal(s.Unloaded, []string{"example.com/shop"}) {
		t.Fatalf("%+v", s)
	}
}

// Nothing in these functions says that the result is not negative, so scan
// does not guess it.
func TestSuggestAllowsNegativeResults(t *testing.T) {
	root := suggestModule(t, map[string]string{"code.go": "package shop\n\n" + `func Hash(s string) int32 {
	h := uint32(17)
	for i := range len(s) {
		h = h*31 + uint32(s[i])
	}
	return int32(h)
}
func ZigZag(n uint32) int32 { return int32(n>>1) ^ -int32(n&1) }
func Find(x, y int) int {
	if x > y {
		return -1
	}
	return y - x
}

type Address struct{ port int }

func (a Address) Port(fallback int) int {
	if a.port == 0 {
		return fallback
	}
	return a.port
}
`})
	s := suggest(t, root, 100)
	if len(s.Rules)+len(s.Others) != 4 {
		t.Errorf("%+v", s)
	}
	for _, r := range s.Rules {
		if strings.HasSuffix(r.Name, "NotNegative") {
			t.Errorf("suggested %s", r.Name)
		}
	}
}
