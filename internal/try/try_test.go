package try

import (
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

// The module declares an old Go version on purpose, since the generated
// driver uses newer features.
var files = map[string]string{
	"go.mod":          "module example.org/pay\n\ngo 1.20\n",
	"ids/ids.go":      "package ids\n\ntype ID uint32\n\ntype Range struct{ Lo, Hi ID }\n",
	"ids/ids_test.go": "package ids\n\nfunc RuleSmall(x ID) bool { return x < 10 }\n",
	"pay.go": `package pay

import "time"

type Quota struct{ limit, used uint64 }

func (q Quota) CanTake(n uint64) bool { return q.used+n <= q.limit }

func Max(p []int) int {
	m := 0
	for _, x := range p {
		if x > m {
			m = x
		}
	}
	return m
}

type Store struct {
	names      map[string]int
	next, prev *Store
	at         *time.Timer
	n          uint8
}

type Span struct{ from, till time.Time }

func Dev(env map[string]string) bool { return env["DEV"] == "1" }

type Celsius float32

func Special(x int) bool { return x == 48211 }
`,
	"shape.go": `package pay

func width(v any) int {
	switch x := v.(type) {
	case string:
		return len(x)
	case []int32:
		return len(x) - 1
	}
	return 0
}

type Shape interface{ sides() int }
type Square struct{ Side int8 }
type Rect struct{ W, H int8 }
type list[T any] []T

func (Square) sides() int  { return 4 }
func (*Rect) sides() int   { return 4 }
func (list[T]) sides() int { return 1 }

func area(s Shape) int {
	switch s := s.(type) {
	case Square:
		return int(s.Side) * int(s.Side)
	case *Rect:
		return 7
	}
	return 0
}

type Drawing struct {
	name  string
	shape Shape
}

type Expr interface{ expr() }
type Lit int
type Neg struct{ X Expr }

func (Lit) expr()  {}
func (*Neg) expr() {}

func depth(e Expr) int {
	if n, ok := e.(*Neg); ok && n != nil {
		return 1 + depth(n.X)
	}
	return 0
}
`,
	"errors/errors.go": "package errors\n\nimport \"errors\"\n\nvar ErrLimit = errors.New(\"limit\")\n\nvar errHidden = errors.New(\"hidden\")\n\nfunc Hidden() error { return errHidden }\n",
	"fail.go": `package pay

import (
	"errors"
	"io"
	"io/fs"

	limits "example.org/pay/errors"
)

var (
	ErrNotFound = errors.New("not found")
	errBusy     = errors.New("busy")
	errLast     error // nil at the start
	errList     error = Problems{"a"} // cannot be compared
)

type Problems []string

func (Problems) Error() string { return "problems" }

type ValidationError struct {
	Field string
	cause error
}

func (e *ValidationError) Error() string { return "invalid " + e.Field }
func (e *ValidationError) Unwrap() error { return e.cause }

type Code int8

func (Code) Error() string { return "code" }

func class(err error) int {
	var invalid *ValidationError
	var path *fs.PathError
	switch {
	case err == nil:
		return 0
	case err == ErrNotFound, err == errBusy:
		return 1
	case errors.Is(err, ErrNotFound):
		return 2
	case errors.Is(err, io.EOF):
		return 3
	case errors.Is(err, limits.ErrLimit):
		return 4
	case errors.As(err, &invalid) && invalid != nil && invalid.Field == "id":
		return 5
	case errors.As(err, &path):
		return 6
	}
	return 7
}

type Outcome struct {
	n   int
	err error
}
`,
	"fail_test.go": `package pay

import (
	"errors"
	"io"
	"reflect"
)

func RuleErrNil(err error) bool       { return err != nil }
func RuleErrAny(err error) bool       { return err == nil }
func RuleErrBusy(err error) bool      { return err != errBusy }
func RuleErrWrapped(err error) bool   { return class(err) != 2 }
func RuleErrEOF(err error) bool       { return class(err) != 3 }
func RuleErrLimit(err error) bool     { return class(err) != 4 }
func RuleErrInvalid(err error) bool   { return class(err) != 5 }
func RuleErrPath(err error) bool      { return class(err) != 6 }
func RuleErrUnknown(err error) bool {
	if err == nil {
		return true
	}
	return err.Error() != "some error"
}
func RuleErrCode(err error) bool {
	var c Code
	return !errors.As(err, &c) || c < 3
}
func RuleErrCause(err error) bool {
	e, ok := err.(*ValidationError)
	return !ok || e == nil || !errors.Is(e.cause, io.EOF)
}
func RuleErrField(o Outcome) bool     { return o.n < 3 || class(o.err) != 2 }
func RuleErrList(errs []error) bool   { return len(errs) < 2 || errs[1] != ErrNotFound }
func RuleErrMap(m map[string]Outcome) bool { return m[""].err != ErrNotFound }
func RuleErrBoth(a, b error) bool     { return class(a) != 4 || class(b) != 7 || errors.Is(b, errLast) }
func RuleErrDistinct(a, b error) bool { return !unknown(a) || !unknown(b) || a != b }
func unknown(err error) bool          { return reflect.TypeOf(err) == reflect.TypeOf(errBusy) && class(err) == 7 }
func RuleErrKept(err error) bool {
	var e *ValidationError
	if errors.As(err, &e) && e != nil && e.Field == "id" {
		e.Field = ""
		return false
	}
	return true
}
`,
	"pay_test.go": `package pay

import (
	"io"
	"math"
	"os"
	"testing"
	"math/big"
	"time"
)

var calls int

func TestMain(m *testing.M) { os.Exit(9) }

func RuleHolds(q Quota, n uint64) bool {
	return q.used > q.limit || q.CanTake(n) || n > q.limit-q.used
}
func RuleOverflow(q Quota, n uint64) bool {
	return q.used > q.limit || !q.CanTake(n) || n <= q.limit-q.used
}
func RuleLoop(p []int) bool {
	for _, x := range p {
		if x == Max(p) {
			return true
		}
	}
	return len(p) == 0
}
func RuleMutates(p []int) bool {
	for i := range p {
		p[i] = 0
	}
	return len(p) < 3
}
func RuleConstant(x int) bool          { return !Special(x) }
func RuleText(s string) bool           { return len(s) < 3 || s[0] != 'z' }
func RulePanics(p []string, i int) bool { return i < 0 || p[i] == p[i] }
func RuleNegative(x int8) bool         { return x > -100 }
func RuleFloat(x float64) bool         { return x < 1000 }
func RuleNaN(x float64) bool           { return x == x }
func RuleInfinite(p []Celsius) bool    { return len(p) == 0 || p[0] < math.MaxFloat32 || p[0] != p[0] || p[0] == math.MaxFloat32 }
func RuleNegativeZero(x float64) bool  { return x != 0 || !math.Signbit(x) }
func RuleArray(p [3]bool) bool         { return !p[1] }
func RulePointer(q *Quota) bool        { return q == nil || q.used < 5 || q.CanTake(0) }
func RuleNil(n int, q *Quota) bool     { return q.used < 7 || n != n }
func RuleShared(a, b *Quota, n uint64) bool {
	if a == nil || b == nil {
		return true
	}
	before := b.used
	a.used += n
	return b.used == before
}
func RuleApart(a, b, c *Quota) bool {
	return a == nil || b == nil || c == nil || a.used+b.used+c.used < 3
}
func RuleKept(q *Quota) bool {
	if q != nil {
		q.used, q.limit = 0, q.used
	}
	return q == nil || q.limit < 3
}
func RuleInner(p **int) bool           { return true }
func RuleForeign(x big.Int) bool       { return true }
func RulePartial(s Store) bool         { return s.at == nil && s.n < 50 }
func RuleNested(s *Store) bool         { return s == nil || s.next == nil || s.next.prev == nil || s.next.n < 9 }
func RuleEach(p []*Quota) bool         { return len(p) < 2 || p[1] == nil || p[1].used < 3 }
func RuleCopied(s Store) bool {
	if s.next != nil {
		s.next.n = 0
	}
	return s.next == nil || s.next.next == nil
}
func RulePointers(s []*[]int) bool     { return true }
func RuleOptional(p *int) bool         { return p == nil || *p < 5 }
func RuleOptionalText(s []*string) bool { return len(s) == 0 || s[0] == nil || len(*s[0]) < 2 }
func RuleTwoOptions(a, b *Celsius) bool { return a == nil || b == nil || *a < 1 || *b < 1 }
func RuleSetsOption(p *bool) bool {
	if p != nil && *p {
		*p = false
		return false
	}
	return true
}
func RuleSetting(env map[string]string) bool { return !Dev(env) }
func RuleNilMap(m map[string]int) bool { return m != nil }
func RuleEmptyMap(m map[string]int) bool { return m == nil || len(m) > 0 }
func RuleMapWrites(m map[string]int) bool {
	n := len(m)
	for k := range m {
		delete(m, k)
	}
	return n < 2
}
func RuleSet(s map[uint8]struct{}, x uint8) bool { _, ok := s[x]; return !ok }
func RuleStructs(m map[int8]Quota) bool { return m[3].used < 9 }
func RuleSharedMap(a, b map[string]int) bool {
	n := len(b)
	if a != nil {
		a["new"] = 1
	}
	return len(b) == n
}
func RuleAnyKey(m map[any]int) bool    { return true }
func RuleAny(v any) bool               { _, list := v.([]int32); return list || width(v) < 3 }
func RuleAnyNumber(v any) bool         { n, ok := v.(int64); return !ok || n < 1000 }
func RuleAnyList(vs []any) bool        { return len(vs) < 2 || vs[1] != any("a") }
func RuleAnyOther(v any) bool          { return v == nil || width(v) != 0 }
func RuleTime(v any) bool              { _, ok := v.(time.Duration); return !ok }
func RuleShape(s Shape) bool           { return area(s) < 50 }
func RuleShapeNil(s Shape) bool        { return s != nil }
func RuleShapeType(s Shape) bool       { _, ok := s.(*Rect); return !ok }
func RuleDrawing(d Drawing) bool       { return area(d.shape) != 7 }
func RuleTree(e Expr) bool             { return depth(e) < 3 }
func RuleShapeKept(s Shape) bool {
	r, ok := s.(*Rect)
	if ok && r != nil && r.W == 3 {
		r.W = 4
		return false
	}
	return true
}
func RuleStringer(s interface{ String() string }) bool { return true }
func RuleReader(r io.Reader) bool                      { return true }
func RuleTimeOrder(a, b time.Time) bool { return !a.Before(b) }
func RuleTimeGap(a, b time.Time) bool   { return b.Sub(a) < 90*time.Second || b.Sub(a) > time.Hour }
func RuleTimeEqual(a, b time.Time) bool { return a.Equal(b) || a.Unix() != b.Unix() }
func RuleTimeZero(t time.Time) bool     { return !t.IsZero() }
func RuleTimeFar(t time.Time) bool      { return t.Year() < 9999 }
// Only a few days before the last time, and after the first, does the date wrap around.
func RuleTimeLast(t time.Time) bool  { return t.AddDate(0, 0, 7).After(t) }
func RuleTimeFirst(t time.Time) bool { return t.AddDate(0, 0, -7).Before(t) }

// The search has to find these on any date. Only 31 March 2001 and 29 February
// 2000 fail, and neither is within 16 days of today or of the start of 2000.
func RuleTimeMonthEnd(t time.Time) bool {
	t = t.UTC()
	return t.Year() != 2001 || t.Month() != time.March || t.AddDate(0, 1, 0).Day() == t.Day()
}
func RuleTimeLeapDay(t time.Time) bool {
	t = t.UTC()
	return t.Year() != 2000 || t.Month() != time.February || t.AddDate(1, 0, 0).Day() == t.Day()
}
func RuleTimeClock(a, b time.Time) bool {
	return a.Round(0) == a || b.Round(0) == b || a.Sub(b) != 5*time.Second
}
func RuleTimeText(name string, t time.Time) bool { return name != "start" || t.Round(0) == t }
func RuleSpans(m map[string]Span) bool {
	for _, s := range m {
		if !s.from.IsZero() && s.till.Before(s.from) {
			return false
		}
	}
	return true
}
func RuleTimeList(ts []*time.Time) bool { return len(ts) < 2 || ts[1] == nil || ts[1].IsZero() }
func RuleTimeHeld(v any) bool           { t, ok := v.(time.Time); return !ok || t.IsZero() }
func RuleUnrepeatable(x int) bool      { calls++; return calls != 5 }
`,
	"external_test.go": `package pay_test

import (
	"example.org/pay"
	"example.org/pay/ids"
)

func RuleRange(r ids.Range) bool  { return r.Lo <= r.Hi }
func RuleSquare(s pay.Shape) bool { _, ok := s.(pay.Square); return !ok }
func RuleOutside(err error) bool  { return err != pay.ErrNotFound }
`,
}

func setup(t *testing.T, extra map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for _, set := range []map[string]string{files, extra} {
		for name, source := range set {
			path := filepath.Join(dir, name)
			if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(source), 0644); err != nil {
				t.Fatal(err)
			}
		}
	}
	return dir
}

func tryAll(t *testing.T, dir, pkg string) map[string]*Result {
	t.Helper()
	report, constants, err := core.FindRules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	var rules []core.Rule
	for _, r := range report.Rules {
		if r.Package == pkg {
			rules = append(rules, r)
		}
	}
	results, err := Run(t.Context(), dir, rules, constants[rules[0].Tested], Options{Tries: 10000, Seed: 1, Budget: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	byName := map[string]*Result{}
	for i := range results {
		byName[results[i].Name] = &results[i]
	}
	return byName
}

func TestRun(t *testing.T) {
	dir := setup(t, nil)
	results := tryAll(t, dir, "example.org/pay")
	for name, want := range map[string]string{
		"RuleHolds": Passed, "RuleInner": Unsupported, "RuleForeign": Unsupported, "RulePointers": Unsupported, "RuleAnyKey": Unsupported, "RuleStringer": Unsupported, "RuleReader": Unsupported, "RuleSharedMap": Passed, "RuleOverflow": Broken,
	} {
		if r := results[name]; r.Status != want {
			t.Errorf("%s: %+v, want %s", name, r, want)
		}
	}
	// Simplified failures are small and written as Go.
	for name, want := range map[string]string{
		"RuleOverflow":     "RuleOverflow(q=Quota{limit: 1, used: 1}, n=18446744073709551615)",
		"RuleLoop":         "RuleLoop(p=[]int{-1})",
		"RuleMutates":      "RuleMutates(p=[]int{0, 0, 0})",
		"RuleConstant":     "RuleConstant(x=48211)",
		"RuleText":         `RuleText(s="zaa")`,
		"RulePanics":       "RulePanics(p=nil, i=0)",
		"RuleNegative":     "RuleNegative(x=-100)",
		"RulePartial":      "RulePartial(s=Store{n: 50})",
		"RulePointer":      "RulePointer(q=&Quota{used: 5})",
		"RuleNil":          "RuleNil(n=0, q=nil)",
		"RuleOptional":     "RuleOptional(p=&[]int{5}[0])",
		"RuleOptionalText": `RuleOptionalText(s=[]*string{&[]string{"aa"}[0]})`,
		"RuleTwoOptions":   "RuleTwoOptions(a=&[]Celsius{1}[0], b=&[]Celsius{1}[0])",
		"RuleSetsOption":   "RuleSetsOption(p=&[]bool{true}[0])",
		"RuleShared":       "RuleShared(a=&Quota{}, b=a, n=1)",
		"RuleApart":        "RuleApart(a=&Quota{}, b=&Quota{}, c=&Quota{used: 3})",
		"RuleKept":         "RuleKept(q=&Quota{used: 3})",
		"RuleSetting":      `RuleSetting(env=map[string]string{"DEV": "1"})`,
		"RuleNilMap":       "RuleNilMap(m=nil)",
		"RuleEmptyMap":     "RuleEmptyMap(m=map[string]int{})",
		"RuleMapWrites":    `RuleMapWrites(m=map[string]int{"": 0, "a": 0})`,
		"RuleSet":          "RuleSet(s=map[uint8]struct{}{0: struct{}{}}, x=0)",
		"RuleStructs":      "RuleStructs(m=map[int8]Quota{3: Quota{used: 9}})",
		"RuleArray":        "RuleArray(p=[3]bool{false, true, false})",
		"RuleNaN":          "RuleNaN(x=math.NaN())",
		"RuleInfinite":     "RuleInfinite(p=[]Celsius{Celsius(math.Inf(1))})",
		"RuleNegativeZero": "RuleNegativeZero(x=math.Copysign(0, -1))",
		"RuleNested":       "RuleNested(s=&Store{next: &Store{prev: &Store{}, n: 9}})",
		"RuleEach":         "RuleEach(p=[]*Quota{nil, &Quota{used: 3}})",
		"RuleAny":          `RuleAny(v="aaa")`,
		"RuleAnyNumber":    "RuleAnyNumber(v=int64(1000))",
		"RuleAnyList":      `RuleAnyList(vs=[]any{nil, "a"})`,
		"RuleAnyOther":     "RuleAnyOther(v=0)",
		"RuleTime":         "RuleTime(v=time.Duration(0))",
		"RuleTimeOrder":    "RuleTimeOrder(a=time.Time{}, b=time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC))",
		"RuleTimeGap":      "RuleTimeGap(a=time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC), b=time.Date(2000, 1, 1, 0, 1, 30, 0, time.UTC))",
		"RuleTimeZero":     "RuleTimeZero(t=time.Time{})",
		"RuleTimeFar":      "RuleTimeFar(t=time.Unix(9223371974719006207, 0).UTC())",
		"RuleTimeLast":     "RuleTimeLast(t=time.Unix(9223371974719179003, 0).UTC())",
		"RuleTimeFirst":    "RuleTimeFirst(t=time.Unix(9223371974719179010, 0).UTC())",
		"RuleTimeMonthEnd": "RuleTimeMonthEnd(t=time.Date(2001, 3, 31, 0, 0, 0, 0, time.UTC))",
		"RuleTimeLeapDay":  "RuleTimeLeapDay(t=time.Date(2000, 2, 29, 0, 0, 0, 0, time.UTC))",
		"RuleTimeClock":    "RuleTimeClock(a=time.Now(), b=time.Now().Add(-5*time.Second))",
		"RuleTimeText":     `RuleTimeText(name="start", t=time.Now())`,
		"RuleSpans":        `RuleSpans(m=map[string]Span{"": Span{from: time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC)}})`,
		"RuleTimeList":     "RuleTimeList(ts=[]*time.Time{nil, &[]time.Time{time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC)}[0]})",
		"RuleTimeHeld":     "RuleTimeHeld(v=time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC))",
		"RuleShape":        "RuleShape(s=Square{Side: 8})",
		"RuleShapeNil":     "RuleShapeNil(s=nil)",
		"RuleShapeType":    "RuleShapeType(s=&Rect{})",
		"RuleShapeKept":    "RuleShapeKept(s=&Rect{W: 3})",
		"RuleDrawing":      "RuleDrawing(d=Drawing{shape: &Rect{}})",
		"RuleTree":         "RuleTree(e=&Neg{X: &Neg{X: &Neg{}}})",
		"RuleCopied":       "RuleCopied(s=Store{next: &Store{next: &Store{}}})",
	} {
		if r := results[name]; r.Status != Broken || r.Failure.Unrepeatable || r.Call() != want {
			t.Errorf("%s: %+v %+v, want %s", name, r, r.Failure, want)
		}
	}
	if r := results["RulePanics"]; !strings.Contains(r.Failure.Panic, "index out of range") {
		t.Errorf("panic: %+v", r.Failure)
	}
	if got := strings.Join(results["RulePartial"].Zeroed, " "); got != "Store.at" {
		t.Errorf("zero fields: %s", got)
	}
	if r := results["RuleFloat"]; r.Status != Broken {
		t.Errorf("float: %+v", r)
	}
	if r := results["RuleTimeEqual"]; r.Status != Broken || r.Failure.Unrepeatable {
		t.Errorf("times in one second: %+v", r)
	}
	if r := results["RuleUnrepeatable"]; r.Status != Broken || !r.Failure.Unrepeatable {
		t.Errorf("unrepeatable: %+v", r)
	}
	if r := tryAll(t, dir, "example.org/pay/ids")["RuleSmall"]; r.Status != Broken || r.Call() != "RuleSmall(x=10)" {
		t.Errorf("package in a subdirectory: %+v", r)
	}
	if again := tryAll(t, dir, "example.org/pay"); again["RuleOverflow"].Call() != results["RuleOverflow"].Call() {
		t.Errorf("same seed gave %s and %s", results["RuleOverflow"].Call(), again["RuleOverflow"].Call())
	}
}

func TestErrors(t *testing.T) {
	dir := setup(t, nil)
	results := tryAll(t, dir, "example.org/pay")
	for name, want := range map[string]string{
		"RuleErrNil":     "err=nil",
		"RuleErrAny":     "err=ErrNotFound",
		"RuleErrBusy":    "err=errBusy",
		"RuleErrWrapped": `err=fmt.Errorf("wrapped: %w", ErrNotFound)`,
		"RuleErrEOF":     "err=io.EOF",
		"RuleErrLimit":   "err=errors.ErrLimit",
		"RuleErrInvalid": `err=&ValidationError{Field: "id"}`,
		"RuleErrPath":    "err=&fs.PathError{}",
		"RuleErrUnknown": `err=errors.New("some error")`,
		"RuleErrCode":    "err=Code(3)",
		"RuleErrCause":   "err=&ValidationError{cause: io.EOF}",
		"RuleErrField":   "o=Outcome{n: 3, err: &ValidationError{cause: ErrNotFound}}",
		"RuleErrList":    "errs=[]error{nil, ErrNotFound}",
		"RuleErrMap":     `m=map[string]Outcome{"": Outcome{err: ErrNotFound}}`,
		// Two packages called errors need two names.
		"RuleErrBoth": `a=errors.ErrLimit, b=errors2.New("some error")`,
		"RuleErrKept": `err=&ValidationError{Field: "id"}`,
	} {
		r := results[name]
		if want = name + "(" + want + ")"; r.Status != Broken || r.Failure.Unrepeatable || r.Call() != want {
			t.Errorf("%s: %+v %+v, want %s", name, r, r.Failure, want)
			continue
		}
		if err := r.Save(dir); err != nil {
			t.Fatal(err)
		}
	}
	if r := results["RuleErrDistinct"]; r.Status != Passed {
		t.Errorf("two unknown errors: %+v %+v", r, r.Failure)
	}
	outside := tryAll(t, dir, "example.org/pay_test")["RuleOutside"]
	if outside.Status != Broken || outside.Call() != "RuleOutside(err=pay.ErrNotFound)" {
		t.Fatalf("external: %+v", outside)
	}
	if err := outside.Save(dir); err != nil {
		t.Fatal(err)
	}
	// The saved tests reproduce the failures.
	if err := os.Remove(filepath.Join(dir, "pay_test.go")); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", ".")
	cmd.Dir = dir
	out, _ := cmd.CombinedOutput()
	for name, r := range results {
		if r.Saved != "" && !strings.Contains(string(out), "FAIL: Test"+name+"_") {
			t.Errorf("no failure for %s: %s", name, out)
		}
	}
	if !strings.Contains(string(out), "FAIL: TestRuleOutside_") {
		t.Errorf("no failure for RuleOutside: %s", out)
	}
}

// Generic types appear in the generated values with their type arguments.
func TestGenericInputs(t *testing.T) {
	dir := setup(t, map[string]string{
		"pay.go": `package pay

type Mark struct{ N uint8 }

type Stack[T any] struct{ items []T }

func (s *Stack[T]) Push(v T) { s.items = append(s.items, v) }

type Pair[A comparable, B any] struct {
	first  A
	second map[A]B
}
`,
		"pay_test.go": `package pay

func RuleShort(s Stack[Mark]) bool { s.Push(Mark{}); return len(s.items) < 2 }

func RuleNoSecond(p Pair[string, Stack[int]]) bool { return len(p.second) == 0 }
`,
	})
	results := tryAll(t, dir, "example.org/pay")
	for name, want := range map[string]string{
		"RuleShort":    "RuleShort(s=Stack[Mark]{items: []Mark{Mark{}}})",
		"RuleNoSecond": `RuleNoSecond(p=Pair[string,Stack[int]]{second: map[string]Stack[int]{"": Stack[int]{}}})`,
	} {
		r := results[name]
		if r == nil || r.Status != Broken || r.Call() != want {
			t.Errorf("%s: %+v, want %s", name, r, want)
			continue
		}
		if err := r.Save(dir); err != nil {
			t.Error(err)
		}
	}
	cmd := exec.Command("go", "vet", ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("the saved tests do not compile: %s", out)
	}
}

func TestSave(t *testing.T) {
	dir := setup(t, nil)
	pay, external := tryAll(t, dir, "example.org/pay"), tryAll(t, dir, "example.org/pay_test")
	saved := []*Result{pay["RuleOverflow"], pay["RuleLoop"], pay["RuleShared"], pay["RuleSetting"], pay["RuleSet"], pay["RuleInfinite"], pay["RuleTime"], pay["RuleTree"], pay["RuleAnyList"], pay["RuleTimeGap"], pay["RuleTimeClock"], pay["RuleTimeText"], pay["RuleSpans"], pay["RuleTimeHeld"], pay["RuleTimeList"], pay["RuleTimeFar"], pay["RuleTimeLast"], pay["RuleTimeFirst"], external["RuleSquare"], external["RuleRange"], tryAll(t, dir, "example.org/pay/ids")["RuleSmall"]}
	for _, r := range saved {
		if err := r.Save(dir); err != nil {
			t.Fatal(err)
		}
		first := r.Saved
		if err := r.Save(dir); err != nil || r.Saved != first {
			t.Fatalf("saving twice: %q %v", r.Saved, err)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, saved[0].Saved), []byte("package pay\n// edited\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := saved[0].Save(dir); err == nil {
		t.Fatal("overwrote an edited file")
	}
	if err := os.Remove(filepath.Join(dir, saved[0].Saved)); err != nil {
		t.Fatal(err)
	}
	if err := saved[0].Save(dir); err != nil {
		t.Fatal(err)
	}
	// The saved tests must compile and fail until the code is fixed.
	source := strings.Replace(files["pay_test.go"], "func TestMain(m *testing.M) { os.Exit(9) }", "var _ = os.Exit\nvar _ testing.TB", 1)
	if err := os.WriteFile(filepath.Join(dir, "pay_test.go"), []byte(source), 0644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "./...")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err == nil {
		t.Fatalf("saved tests passed: %s", out)
	}
	for _, r := range saved {
		if !strings.Contains(string(out), "FAIL: Test"+r.Name+"_") {
			t.Errorf("no failure for %s: %s", r.Name, out)
		}
	}
}

func TestCrash(t *testing.T) {
	dir := setup(t, map[string]string{"pay_test.go": `package pay

import (
 "os"
 "runtime/debug"
)

// Reach a real stack overflow before the driver's per-call timeout even
// on a busy machine. This limit applies only to the test program.
func init() { debug.SetMaxStack(1 << 20) }

func RuleFirst(x int) bool { return true }
func RuleExits(x int) bool { os.Exit(4); return true }
func RuleMemory(n int) bool { return n < 1<<40 || len(make([]int, 1<<45)) != 7 }
func RuleSmallToo(n int) bool { return n < 1<<40 && n != 9 || len(make([]int, 1<<45)) != 7 }
func RuleSmallFails(n int) bool { return n < 1<<40 && n != 12 || n != 12 && len(make([]int, 1<<45)) != 7 }
func RuleDeep(n int) bool { return n < 1<<40 || RuleDeep(n) }
func RuleLater(x int) bool { return x != 7 }
`})
	results := tryAll(t, dir, "example.org/pay")
	var got []string
	for _, name := range []string{"RuleFirst", "RuleExits", "RuleMemory", "RuleSmallToo", "RuleSmallFails", "RuleDeep", "RuleLater"} {
		got = append(got, results[name].Status)
	}
	if !reflect.DeepEqual(got, []string{Passed, Crashed, Passed, Crashed, Broken, Passed, Broken}) || !strings.Contains(results["RuleExits"].Message, "exit status 4") {
		t.Fatalf("%v %+v", got, results["RuleExits"])
	}
	for _, name := range []string{"RuleMemory", "RuleDeep"} {
		if r := results[name]; r.Tried == 0 || !strings.Contains(r.Message, "4096") {
			t.Errorf("%+v", r)
		}
	}
	if call := results["RuleSmallFails"].Call(); call != "RuleSmallFails(n=12)" {
		t.Error(call)
	}
}

func TestHang(t *testing.T) {
	dir := setup(t, map[string]string{"pay_test.go": `package pay

func RuleHangs(x int) bool { for x == 7 {}; return true }
func RuleLater(x int) bool { return true }
`})
	results := tryAll(t, dir, "example.org/pay")
	if r := results["RuleHangs"]; r.Status != Broken || !r.Failure.Hung || r.Call() != "RuleHangs(x=7)" {
		t.Fatalf("%+v %+v", r, r.Failure)
	}
	if results["RuleLater"].Status != Passed {
		t.Fatalf("%+v", results["RuleLater"])
	}
	hangs := map[string]*Result{"RuleHangs": results["RuleHangs"]}
	if saved := saveAll(t, dir, ".", hangs); len(saved) != 1 {
		t.Errorf("RuleHangs is not saved: %+v", results["RuleHangs"].Failure)
	}
}

// Code that sleeps or waits for a timer runs with a clock that skips the time.
func TestWaits(t *testing.T) {
	dir := setup(t, map[string]string{"wait/wait.go": "package wait\n", "wait/wait_test.go": `package wait

import (
	"context"
	"time"
)

var never = make(chan int)

func retry(ctx context.Context, n uint8, wait time.Duration) int {
	ctx, cancel := context.WithTimeout(ctx, 30*time.Second)
	defer cancel()
	for i := 0; i < int(n); i++ {
		select {
		case <-ctx.Done():
			return i
		case <-time.After(wait):
		}
	}
	return int(n)
}
func RuleRetry(ctx context.Context, n uint8, wait time.Duration) bool { return retry(ctx, n, wait) <= int(n) }
func RuleGivesUp(n uint8, wait time.Duration) bool { return n > 200 || retry(context.Background(), n, wait) == int(n) }
func RuleSleeps(s int32) bool { a := time.Now(); time.Sleep(time.Duration(s) * time.Hour); return time.Since(a) >= 0 }
func RuleStuck(x uint8) bool { if x == 7 { <-make(chan int) }; return true }
func RuleForeign(x uint8) bool { if x == 7 { <-never }; return true }
func RuleLoops(x uint8) bool { time.Sleep(time.Duration(x) * time.Hour); for x == 7 {}; return true }
func RuleHelper(x uint8) bool { done := make(chan bool); go func() { time.Sleep(time.Hour); done <- x < 100 }(); return <-done }
func RuleLeaks(x uint8) bool { go func() { <-make(chan int) }(); time.Sleep(time.Hour); return x < 100 }
`})
	results := tryAll(t, dir, "example.org/pay/wait")
	for _, name := range []string{"RuleRetry", "RuleSleeps"} {
		if r := results[name]; r.Status != Passed || r.Tried < 1000 {
			t.Errorf("%s: %+v %+v", name, r, r.Failure)
		}
	}
	for name, want := range map[string]struct {
		call string
		hung bool
	}{
		"RuleGivesUp": {"", false},
		"RuleStuck":   {"RuleStuck(x=7)", true},
		"RuleLoops":   {"RuleLoops(x=7)", true},
		"RuleHelper":  {"RuleHelper(x=100)", false},
	} {
		if r := results[name]; r.Status != Broken || !r.Failure.Waits || r.Failure.Hung != want.hung || want.call != "" && r.Call() != want.call {
			t.Errorf("%s: %+v %+v", name, r, r.Failure)
		}
	}
	if r := results["RuleForeign"]; r.Status != Unsupported || !strings.Contains(r.Message, "before the rule ran") {
		t.Errorf("RuleForeign: %+v %+v", r, r.Failure)
	}
	// A test cannot stop code that never ends, and would blame goroutines that
	// the rule left behind.
	for name, why := range map[string]string{"RuleLoops": "never ends", "RuleLeaks": "goroutines"} {
		if r := results[name]; r.Failure == nil || !strings.Contains(r.Failure.NotSaved, why) {
			t.Errorf("%s: %+v %+v", name, r, r.Failure)
		}
	}
	if saved := saveAll(t, dir, "./wait", results); len(saved) != 3 {
		t.Errorf("saved %d tests", len(saved))
	}
}

func TestEarlyReturns(t *testing.T) {
	dir := setup(t, map[string]string{"pay_test.go": `package pay

func RuleGuard(x, y uint8) bool {
	if x > 200 { return true /* not covered */ }; if y > 200 {
		return true
	}
	return true
}
func RuleAll(x uint8) bool {
	switch {
	case x < 100:
		return true
	default:
		return true
	}
	return RuleGuard(x, x)
}
func RuleFinds(p []int) bool {
	for range p {
		return true
	}
	return len(p) == 0
}
func RuleOneOf(x bool) bool {
	switch x {
	case true, false:
		return true
	}
	return false
}
func RuleNone(x int) bool { return x == x }
func RuleLate(x uint64) bool {
	if x < 1000 {
		return true
	}
	return x < 1000
}
func RuleChecks(p []uint8) bool {
	if len(p) == 0 {
		for _, x := range p {
			if x == 0 {
				return false
			}
		}
		return true
	}
	return len(p) > 0
}
`, "external_test.go": `package pay_test

func RuleElsewhere(x bool) bool {
	if x {
		return true
	}
	return !x
}
`})
	results := tryAll(t, dir, "example.org/pay")
	for _, name := range []string{"RuleFinds", "RuleOneOf", "RuleNone", "RuleChecks"} {
		if r := results[name]; r.Status != Passed || r.Early != 0 || r.EarlyAt != nil {
			t.Errorf("%s: %+v", name, r)
		}
	}
	if r := results["RuleGuard"]; r.Status != Passed || r.Early == 0 || r.Early >= r.Tried || r.EarlyAt.Line != 4 && r.EarlyAt.Line != 5 {
		t.Errorf("some: %+v", r)
	}
	if r := results["RuleAll"]; r.Status != BarelyTested || r.Early != r.Tried || r.Tried != 10000 {
		t.Errorf("all: %+v", r)
	}
	if r := results["RuleLate"]; r.Status != Broken || r.Call() != "RuleLate(x=1000)" {
		t.Errorf("broken: %+v", r)
	}
	if r := tryAll(t, dir, "example.org/pay_test")["RuleElsewhere"]; r.Status != Passed || r.Early == 0 || r.EarlyAt.File != "external_test.go" {
		t.Errorf("external: %+v", r)
	}
}

func TestBarely(t *testing.T) {
	for _, tc := range []struct {
		tried, early int
		want         bool
		text         string
	}{
		{10000, 0, false, "No failing input in 10000 tries."},
		{10000, 9900, false, "No failing input in 10000 tries."},
		{10000, 9901, true, "No failing input in 10000 tries. But only 99 of them got past an early return true."},
		{10000, 9999, true, "No failing input in 10000 tries. But only 1 of them got past an early return true."},
		{10000, 10000, true, "No failing input in 10000 tries. But all of them ended at an early return true, so the rest of the rule was never checked."},
		// A slow rule gets few inputs, and -n can ask for few or many.
		{60, 30, false, "No failing input in 60 tries."},
		{12, 0, false, "No failing input in 12 tries."},
		{1000000, 999000, false, "No failing input in 1000000 tries."},
	} {
		if got := Barely(tc.tried, tc.early); got != tc.want {
			t.Errorf("Barely(%d, %d) = %v", tc.tried, tc.early, got)
		}
		if got := NoFailure(tc.tried, tc.early); got != tc.text {
			t.Errorf("NoFailure(%d, %d) = %q", tc.tried, tc.early, got)
		}
	}
}
