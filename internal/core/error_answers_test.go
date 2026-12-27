package core_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const failureFixture = "../../testdata/conformance/m100_errors"

// Compare compiled functions that look at errors with fresh and restored IR and
// both Lean definitions. What a record says that means nothing gets junk, so the
// results show whether anything reads it.
func TestErrorAnswers(t *testing.T) {
	checkPointerValues(t, failureFixture, "TestNativeErrors", "failures", map[string]pointerShape{
		"Both":       {pointerTotal, 32},
		"CodeOf":     {pointerTotal, 32},
		"Count":      {pointerLoops, 5},
		"Direct":     {pointerTotal, 32},
		"First":      {pointerLoops, 6},
		"Hide":       {pointerTotal, 32},
		"Kept":       {pointerTotal, 32},
		"Lost":       {pointerTotal, 32},
		"Missing":    {pointerTotal, 32},
		"NameOf":     {pointerPanics, 32},
		"Open":       {pointerTotal, 7},
		"Pass":       {pointerTotal, 32},
		"Path":       {pointerTotal, 32},
		"Quoted":     {pointerTotal, 32},
		"Retry":      {pointerTotal, 32},
		"Same":       {pointerTotal, 32},
		"StepOf":     {pointerTotal, 32},
		"Sum":        {pointerLoops, 5},
		"Switch":     {pointerTotal, 32},
		"Try.Failed": {pointerTotal, 32},
		"Wrap":       {pointerTotal, 32},
	}, "Both", "CodeOf", "Count", "First", "Hide", "Kept", "Lost", "Missing", "Pass", "Path", "Retry", "Same", "Sum", "Switch", "Try.Failed", "Wrap")
}

func TestErrorAnswerUses(t *testing.T) {
	const follow = "whose Is, As or Unwrap method Vergo cannot follow"
	for name, want := range map[string]string{
		"Alike":   "comparison of two errors, of which neither is a known package variable",
		"Branch":  follow,
		"Cause":   "field Err of type error is not modeled",
		"Forever": "may call the Error method of *failures.Endless",
		"Inside":  "may call the Error method of failures.Loud",
		"Panics":  "an Error method that may panic",
		"Equal":   "can be equal to the variable ErrCode",
		"Holds":   "which the code also looks for",
		"Joined":  "unsupported callee: errors.Join",
		"Last":    "unsupported SSA instruction: c",
		"Wrong":   "errors.As that panics",
		"Late":    "store to a local variable after its address was used",
		"Matches": follow,
		"Set":     "Reset can change it",
		"Shows":   "may call the Error method of failures.Loud",
		"Swapped": "a format that Vergo cannot read",
		"Text":    "message of an error",
		"Timeout": "looks for an interface",
	} {
		if _, err := core.Load(failureFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that reads an answer where it may mean
// nothing, or that changes what the answers of an error say.
func TestErrorAnswerBoundary(t *testing.T) {
	const id = "record:error"
	record := func(change func(*core.Record)) func(*core.Program) {
		return func(p *core.Program) {
			set := func(p *core.Program) {
				r := p.Records[id]
				r.Fields, r.Types, r.Answers = slices.Clone(r.Fields), slices.Clone(r.Types), slices.Clone(r.Answers)
				change(&r)
				p.Records[id] = r
			}
			set(p)
			for _, c := range p.Callees {
				set(c)
			}
		}
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"direct read": {"Missing", "read directly", func(p *core.Program) {
			*p.Entry = core.Node{Kind: "return", Values: []*core.Expr{{Op: "field", Type: "bool", ID: 1, Args: []*core.Expr{{Op: "arg", Type: id}}}}}
		}},
		"other search": {"Missing", "read directly", func(p *core.Program) { p.Callees[0].Entry.Cond.Args[1].Value = "2" }},
		"other name":   {"Missing", "read directly", func(p *core.Program) { p.Callees[0].Package = "other" }},
		"other subject": {"Missing", "read directly", func(p *core.Program) {
			p.Callees[0].TypeArgs = []string{"var io.EOF"}
		}},
		"leaves":         {"Missing", "read directly", record(func(r *core.Record) { r.Leaves = 0 })},
		"many leaves":    {"Missing", "invalid answers", record(func(r *core.Record) { r.Leaves = 9 })},
		"no kinds":       {"Missing", "invalid answer", record(func(r *core.Record) { r.Answers[0].Kinds = nil })},
		"unknown kind":   {"Missing", "invalid answer", record(func(r *core.Record) { r.Answers[0].Kinds = []int{4} })},
		"other kinds":    {"Lost", "read directly", record(func(r *core.Record) { r.Answers[0].Kinds = []int{1} })},
		"wrong field":    {"Missing", "invalid answer", record(func(r *core.Record) { r.Answers[0].Field = 0 })},
		"twice":          {"Lost", "invalid answer", record(func(r *core.Record) { r.Answers[1].Of = r.Answers[0].Of })},
		"no answers":     {"Missing", "invalid interface record", record(func(r *core.Record) { r.Answers = nil })},
		"no value":       {"CodeOf", "invalid interface record", record(func(r *core.Record) { r.Answers[0].Value = 0 })},
		"other value":    {"CodeOf", "invalid answer", record(func(r *core.Record) { r.Answers[0].Value = 1 })},
		"untested value": {"Direct", "a value is taken from an interface", func(p *core.Program) { p.Entry.No.Cond.Args[1].Value = "2" }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, failureFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

// Go compares the values that two errors hold, but the model knows an error
// variable only by its name. It has to refuse variables that can be equal, and
// to accept those that never are.
func TestEqualErrorVariables(t *testing.T) {
	enterProbeModule(t, `package probe

import (
	"errors"
	"fmt"
	"math"
)

type num struct{ c int }

func (num) Error() string { return "num" }

type text string

func (text) Error() string { return "text" }

type empty struct{}

func (empty) Error() string  { return "empty" }

type hollow struct{ _ [0]int }

func (*hollow) Error() string { return "hollow" }

type ptr struct{ c int }

func (*ptr) Error() string { return "ptr" }

type ratio struct{ f float64 }

func (ratio) Error() string { return "ratio" }

var (
	One, Uno     error = num{1}, num{1}
	Two          error = num{2}
	Zero, Null   error = num{}, num{0}
	A, Also      error = text("a"), text("a")
	B            error = text("b")
	E, F         error = empty{}, empty{}
	H, I         error = &hollow{}, &hollow{}
	P, Q         error = &ptr{1}, &ptr{1}
	Nil, Nought  error = (*ptr)(nil), (*ptr)(nil)
	shared             = &ptr{2}
	S, T         error = shared, shared
	NaN          error = ratio{math.NaN()}
	New, Newer         = errors.New("a"), errors.New("a")
	Wraps              = fmt.Errorf("w: %w", One)
	Boxed              = fmt.Errorf("w: %w", num{1})
	Deep               = fmt.Errorf("w: %w", Wraps)
	Fresh              = fmt.Errorf("w: %w", New)
	Copy               = One
)

func pick(b bool) error {
	if b {
		return One
	}
	return New
}

func Values() bool          { return One == Uno }
func Zeros() bool           { return Zero == Null }
func Texts() bool           { return A == Also }
func Empties() bool         { return E == F }
func Hollows() bool         { return H == I }
func Nils() bool            { return Nil == Nought }
func Shared() bool          { return S == T }
func NotItself() bool       { return NaN == NaN }
func Is(b bool) bool        { return errors.Is(pick(b), Uno) }
func Wrapped() bool         { return errors.Is(Wraps, Uno) }
func Held() bool            { return errors.Is(Boxed, Uno) }
func Twice() bool           { return errors.Is(Deep, Uno) }
func Local(n int) bool      { return errors.Is(fmt.Errorf("w: %w", num{n}), One) }
func Generic(n int) bool    { return errors.Is(wrap(num{n}), One) }
func wrap[T error](e T) error { return fmt.Errorf("w: %w", e) }
func Switch(err error) int {
	switch err {
	case One:
		return 1
	case Uno:
		return 2
	}
	return 0
}

func OtherValues(err error) bool { return One == Two || err == One || err == Two }
func OtherTexts() bool           { return A == B }
func OtherTypes() bool           { return One == A }
func Pointers() bool             { return P == Q }
func NilOrNot() bool             { return P == Nil }
func News(err error) bool        { return New == Newer || errors.Is(err, New) || errors.Is(err, Newer) }
func WrapsNew() bool             { return errors.Is(Fresh, New) && !errors.Is(Fresh, Newer) }
func Same() bool                 { return Copy == One && errors.Is(Deep, One) }
func Unasked(b bool) bool        { return errors.Is(pick(b), New) }
func NewPointer(n int) bool      { return errors.Is(fmt.Errorf("w: %w", &ptr{n}), P) }
`)
	for name, want := range map[string]string{
		"Values":    "error variable One can be equal to Uno, because both hold a probe.num",
		"Zeros":     "error variable Zero can be equal to Null",
		"Texts":     "error variable A can be equal to Also",
		"Empties":   "error variable E can be equal to F",
		"Hollows":   "error variable H can be equal to I",
		"Nils":      "error variable Nil can be equal to Nought",
		"Shared":    "error variable S can be equal to T",
		"NotItself": "package variable NaN is not a known constant",
		"Is":        "error variable One can be equal to Uno",
		"Wrapped":   "error variable Wraps wraps an error that can be equal to Uno",
		"Held":      "error variable Boxed wraps an error that can be equal to Uno",
		"Twice":     "error variable Deep wraps an error that can be equal to Uno",
		"Local":     "fmt.Errorf that wraps an error that can be equal to the variable One",
		"Generic":   "fmt.Errorf that wraps an error that can be equal to the variable One",
		"Switch":    "can be equal to",
	} {
		if _, err := core.Load(".", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	for _, name := range []string{"OtherValues", "OtherTexts", "OtherTypes", "Pointers", "NilOrNot", "News", "WrapsNew", "Same", "Unasked", "NewPointer"} {
		if _, err := core.Load(".", ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}
