package main

import (
	"os/exec"
	"strings"
	"testing"
)

// The functions that these rules call get code from outside, such as a store or
// a clock. A proof must hold for whatever that code returns.
const unknownSource = `package pay

import (
	"errors"
	"fmt"
	"time"
)

type User struct {
	Name  string
	Admin bool
}

type Store interface {
	Balance(id int) (int, error)
	Owner(id int) *User
	Count() int
	Log(text string)
}

func Balance(s Store, id int) (int, error) {
	if id <= 0 {
		return 0, errors.New("no account")
	}
	n, err := s.Balance(id)
	if err != nil {
		return 0, err
	}
	s.Log("read")
	return max(n, 0), nil
}

func Retry(s Store, id, times int) (int, error) {
	for i := 0; i < times; i++ {
		if n, err := s.Balance(id); err == nil {
			return max(n, 0), nil
		}
	}
	return 0, errors.New("gave up")
}

func Seen(s Store, times int) int {
	n := 0
	for i := 0; i < times; i++ {
		if s.Count() > 0 {
			n++
		}
	}
	return n
}

func OwnerName(s Store, id int) string {
	u := s.Owner(id)
	if u == nil || u.Name == "" {
		return "nobody"
	}
	return u.Name
}

func SecondName(s Store, id int) string {
	if s.Owner(id) == nil {
		return "nobody"
	}
	return s.Owner(id).Name
}

func Pages(s Store, size int) int {
	n := s.Count()
	if n <= 0 || size <= 0 {
		return 0
	}
	return (n-1)/size + 1
}

type Service struct {
	store Store
	price func(id int) int
	limit int
}

func (s Service) Pay(id int) int { return min(max(s.price(id), 0), s.limit) }
func (s Service) Left(id int) (int, error) {
	n, err := Balance(s.store, id)
	if err != nil {
		return 0, err
	}
	return max(n-s.Pay(id), 0), nil
}

type Limiter struct {
	now    func() int64
	last   int64
	tokens int
}

func (l *Limiter) Allow() bool {
	if n := l.now(); n > l.last {
		l.last = n
		l.tokens = 3
	}
	if l.tokens <= 0 {
		return false
	}
	l.tokens--
	return true
}

type Token struct{ Expires time.Time }

func (t Token) Valid() bool                { return time.Now().Before(t.Expires) }
func Newer(a, b time.Time) bool            { return a.After(b) }

type Window struct {
	now   func() time.Time
	last  time.Time
	every time.Duration
}

func (w *Window) Allow() bool {
	n := w.now()
	if n.Sub(w.last) < w.every {
		return false
	}
	w.last = n
	return true
}

func Age(t time.Time) time.Duration { return max(time.Since(t), 0) }

var ErrMissing = errors.New("missing")

func Find(s Store, id int) (int, error) {
	n, err := s.Balance(id)
	if errors.Is(err, ErrMissing) {
		return 0, nil
	}
	if err != nil {
		return 0, fmt.Errorf("balance of %d: %w", id, err)
	}
	return n, nil
}

func Best(f func(int) int, xs []int) int {
	best := 0
	for _, x := range xs {
		best = max(best, f(x))
	}
	return best
}
`

const unknownTests = `package pay

import (
	"errors"
	"time"
)

func RuleBalanceNotNegative(s Store, id int) bool { n, _ := Balance(s, id); return n >= 0 }
func RuleBalanceError(s Store, id int) bool       { n, err := Balance(s, id); return err == nil || n == 0 }
func RuleBadID(s Store, id int) bool              { _, err := Balance(s, id); return id > 0 || err != nil }
func RuleRetry(s Store, id, times int) bool       { n, err := Retry(s, id, times); return n >= 0 && (err == nil || n == 0) }
func RuleSeen(s Store, times int) bool            { n := Seen(s, times); return n >= 0 && n <= max(times, 0) }
func RuleOwnerNamed(s Store, id int) bool         { return OwnerName(s, id) != "" }
func RulePages(s Store, size int) bool            { return Pages(s, size) >= 0 }
func RulePayInRange(s Service, id int) bool       { n := s.Pay(id); return n <= s.limit && (n >= 0 || s.limit < 0) }
func RuleLeft(s Service, id int) bool             { n, err := s.Left(id); return n >= 0 && (err == nil || n == 0) }
func RuleAllowTwice(l Limiter) bool {
	if l.tokens < 0 {
		return true
	}
	l.Allow()
	l.Allow()
	return l.tokens >= 0
}
func RuleSameAnswer(s Store) bool { n := s.Count(); m := n; return n == m }
func RuleRange(s Store) bool      { n := s.Count(); return n <= 0 || n-1 < n }
func RuleNow(d time.Duration) bool { t := time.Now(); return !Newer(t, t) || d == 0 }
func RuleBest(f func(int) int, xs []int) bool { return Best(f, xs) >= 0 }
func RuleAskInLoop(s Store, xs []int) bool {
	for _, x := range xs {
		if n, _ := Balance(s, x); n < 0 {
			return false
		}
	}
	return true
}


// What a clock returns is a time like any other, and an error is an error.
func RuleWindowKeeps(w Window) bool   { before := w.last; return w.Allow() || w.last.Equal(before) }
func RuleWindowGap(w Window) bool     { before := w.last; return !w.Allow() || w.last.Sub(before) >= w.every }
func RuleAge(t time.Time) bool        { return Age(t) >= 0 }
func RuleFindHides(s Store, id int) bool { _, err := Find(s, id); return !errors.Is(err, ErrMissing) }
func RuleFindZero(s Store, id int) bool  { n, err := Find(s, id); return err == nil || n == 0 }
func RuleFalseFind(s Store, id int) bool { _, err := Find(s, id); return err == nil }
func RuleFalseFindSame(s Store, id int) bool { _, a := s.Balance(id); _, b := s.Balance(id); return errors.Is(a, ErrMissing) == errors.Is(b, ErrMissing) }
func RuleFalseWindow(w Window) bool      { return w.Allow() == w.Allow() }

// The clock is never turned back, see TestClockRules.
func RuleLater(n int) bool               { a := time.Now(); return !time.Now().Before(a) || n == 0 }
func RuleFalseLater(n int) bool          { a := time.Now(); return !a.Before(time.Now()) || n == 0 }
func RuleFalseEpoch(n int) bool          { return time.Now().Unix() > 0 || n == 0 }

// Two calls can return different things, even with the same arguments.
func RuleFalseSameCall(s Store) bool             { return s.Count() == s.Count() }
func RuleFalseSameArgument(s Store, id int) bool { a, _ := s.Balance(id); b, _ := s.Balance(id); return a == b }
func RuleFalseSameError(s Store, id int) bool    { _, a := s.Balance(id); _, b := s.Balance(id); return (a == nil) == (b == nil) }
func RuleFalseSameParts(s Store, id int) bool    { n, err := s.Balance(id); return (n == 0) == (err != nil) }

// So can two calls of a function that asks.
func RuleFalseCallee(s Store, id int) bool        { a, _ := Balance(s, id); b, _ := Balance(s, id); return a == b }
func RuleFalseLoopCallee(s Store, times int) bool { return Seen(s, times) == Seen(s, times) }
func RuleFalseMethod(l Limiter) bool              { return l.Allow() == l.Allow() }
func RuleFalseFunction(f func(int) int, x int) bool { return f(x) == f(x) }
func RuleFalseField(s Service, id int) bool       { return s.Pay(id) == s.Pay(id) }

// So can the passes of a loop.
func RuleFalsePasses(s Store, times int) bool { n := Seen(s, times); return n == 0 || n == times }
func RuleFalseFirstTry(s Store, id int) bool  { _, a := Retry(s, id, 1); _, b := Retry(s, id, 2); return a != nil || b == nil }
func RuleFalseRuleLoop(s Store, times int) bool {
	first := s.Count()
	for i := 0; i < times; i++ {
		if s.Count() != first {
			return false
		}
	}
	return true
}

// What one call returned says nothing about the pointer of the next one.
func RuleFalseSecondPointer(s Store, id int) bool { return SecondName(s, id) != "?" }
func RuleFalsePointer(s Store, id int) bool       { return s.Owner(id).Name != "?" }

func RuleFalseWrap(s Store) bool     { n := s.Count(); return n+1 > n }
func RuleFalseText(s Store, id int) bool { return OwnerName(s, id) != "root" }
func RuleClock(n int) bool           { return !Newer(time.Now(), time.Now()) || n == 0 }
func RuleFalseClock(n int) bool      { b, a := time.Now(), time.Now(); return !Newer(a, b) || n == 0 }
func RuleFalseToken(t Token) bool    { return !t.Valid() || t.Valid() }

// The code itself leaves out what it calls. That is not an input.
func RuleFalseNil(id int) bool        { var s Service; return s.Pay(id) == 0 || true }
func RuleFalseNilLimiter(n int) bool  { l := Limiter{tokens: n}; l.Allow(); return true }
func RuleFalseNilStore(id int) bool   { _, err := Balance(nil, id); return err != nil || true }
`

func TestUnknownCallRules(t *testing.T) {
	proveRules(t, unknownSource, unknownTests, strings.Count(unknownTests, "\nfunc Rule"))
}

// The report names the calls once for all rules, and the search shows what the
// code from outside returned.
func TestUnknownCallsAreReported(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	writeModuleFile(t, root, "go.mod", "module example.org/pay\n\ngo 1.26\n")
	writeModuleFile(t, root, "pay.go", unknownSource)
	writeModuleFile(t, root, "pay_test.go", `package pay

func RulePages(s Store, size int) bool      { return Pages(s, size) >= 0 }
func RulePayInRange(s Service, id int) bool { return s.Pay(id) <= s.limit }
func RuleSameTwice(s Store) bool            { return Pages(s, 1) == Pages(s, 1) }
`)
	_, text, err := verifyRules(root, []string{"./..."}, nil)
	if err == nil {
		t.Error("no broken rule")
	}
	for _, want := range []string{
		"proved   RulePages", "proved   RulePayInRange", "broken   RuleSameTwice",
		"Assumes: These calls run code that Vergo does not know: Service.price, Store.Count.",
		"is not nil.",
		"RuleSameTwice(s=Store whose Count returns 0, then Count returns 1)",
		"Save it as a Go test with vergo try -run '^RuleSameTwice$' -save",
	} {
		if strings.Count(text, want) != 1 {
			t.Errorf("the report does not say once %q\n%s", want, text)
		}
	}
}
