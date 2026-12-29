package try

import (
	"os/exec"
	"strings"
	"testing"
)

// The search writes the code behind interfaces and functions itself, and shows
// what this code returned.
func TestFakes(t *testing.T) {
	dir := setup(t, map[string]string{
		"go.mod":      "module example.org/pay\n\ngo 1.23\n",
		"pay_test.go": "package pay\n",
		"till/till.go": `package till

import (
	"context"
	"errors"
	"iter"
)

type Item struct {
	Name string
	N    int
}

type Store interface {
	Get(id int) (int, error)
	Item(id int) *Item
	Log(text string)
}

type Lists interface{ All(x *Item) []int }

type Rows interface {
	Each(fn func(x Item) bool) error
	In(fn func(s Store) error) error
	All() iter.Seq2[int, string]
}

func Count(r Rows) (n int, err error) {
	err = r.Each(func(x Item) bool { n += x.N; return n < 10 })
	return n, err
}

func Longest(r Rows) string {
	best := ""
	for _, s := range r.All() {
		if len(s) > len(best) {
			best = s
		}
		if len(s) == 3 {
			break
		}
	}
	return best
}

func Logged(r Rows) (n int) {
	_ = r.In(func(s Store) error {
		if s == nil {
			return errors.New("none")
		}
		s.Log("x")
		n++
		return nil
	})
	return n
}

type Service struct {
	Store Store
	price func(string) int
}

type Closed struct {
	Out chan int
	run func() chan int
}

func Sum(s Store, n int) int {
	total := 0
	for i := 0; i < n; i++ {
		x, err := s.Get(i)
		if err == nil {
			total += min(max(x, 0), 9)
		}
		s.Log("x")
	}
	return total
}

type Remote interface{ Load(ctx context.Context, id int) (int, error) }

func Load(r Remote, ctx context.Context, id int) int {
	if ctx.Err() != nil {
		return -1
	}
	n, _ := r.Load(ctx, id)
	return max(n, 0)
}

func Check(s Store) error {
	if x, err := s.Get(1); err != nil || x == 0 {
		return errors.New("none")
	}
	return nil
}
`,
		"lib/internal/mark/mark.go": "package mark\n\ntype Mark struct{ N int }\n",
		"lib/lib.go": `package lib

import "example.org/pay/lib/internal/mark"

type Marker interface{ Mark(m mark.Mark) int }
`,
		"till/till_test.go": `package till

import (
	"context"

	"example.org/pay/lib"
)

// No file here can write a type with this method.
func RuleMarker(m lib.Marker) bool { return m == nil }

func RuleSame(s Store) bool       { a, _ := s.Get(1); b, _ := s.Get(1); return a == b }
func RuleError(s Store) bool      { _, err := s.Get(1); return err == nil }
func RuleItem(s Store) bool       { x := s.Item(3); return x == nil || x.N < 5 }
func RuleSum(s Store, n int) bool { return n > 3 || Sum(s, n) < 20 }
func RuleLists(l Lists) bool      { return len(l.All(nil)) < 2 }
func RuleField(s Service) bool    { return s.price("a") <= s.price("b") }
func RuleBoth(s Service) bool     { return Check(s.Store) != nil || s.price("a") != 7 }
func RuleFunc(f func(int) (string, bool)) bool { x, ok := f(1); return !ok || x == "" }
func RuleEach(r Rows) bool { n, _ := Count(r); return n < 5 }
func RuleEachError(r Rows) bool { _, err := Count(r); return err == nil }
func RuleAll(r Rows) bool { return len(Longest(r)) < 2 }
func RuleLogged(r Rows) bool { return Logged(r) < 2 }
func RuleLoggedPositive(r Rows) bool { return Logged(r) >= 0 }
func RuleHolds(s Store, n int) bool { return n > 99 || Sum(s, n) >= 0 }
func RuleContext(ctx context.Context, r Remote) bool { return Load(r, ctx, 1) < 5 }
func RuleCanceled(ctx context.Context) bool { return ctx.Err() == nil }
func RuleClosed(c Closed) bool    { return c.run() == nil }
func RuleEndless(s Store) bool    { for { if n, _ := s.Get(0); n*0 == 1 { return true } } }
`,
	})
	results := tryAll(t, dir, "example.org/pay/till")
	for name, want := range map[string]string{
		"RuleSame":    "RuleSame(s=Store whose Get returns 0, nil, then Get returns 1, nil)",
		"RuleError":   "RuleError(s=Store whose Get returns 0, an error)",
		"RuleItem":    "RuleItem(s=Store whose Item returns &Item{N: 5})",
		"RuleLists":   "RuleLists(l=Lists whose All returns []int{0, 0})",
		"RuleField":   "RuleField(s=Service{Store: any Store, price: a function that returns 0, then returns -1})",
		"RuleBoth":    "RuleBoth(s=Service{Store: Store whose Get returns 1, nil, price: a function that returns 7})",
		"RuleContext": "RuleContext(ctx=context.Background(), r=Remote whose Load returns 5, nil)",
		"RuleEach":    "RuleEach(r=Rows whose Each calls its function with Item{N: 5}, then Each returns nil)",
		"RuleAll":     `RuleAll(r=Rows whose All returns iter.Seq2[int,string] that calls its function with 0, "aa")`,
		"RuleLogged":  "RuleLogged(r=Rows whose In calls its function with any Store, then In calls its function with any Store, then In returns nil)",
		"RuleFunc":    `RuleFunc(f=a function that returns "a", true)`,
	} {
		if r := results[name]; r.Status != Broken || r.Failure.Unrepeatable || !r.Failure.Outside || r.Call() != want {
			t.Errorf("%s: %+v %+v, want %s", name, r, r.Failure, want)
		}
	}
	if r := results["RuleSum"]; r.Status != Broken || strings.Count(r.Call(), "then Get returns") != 2 {
		t.Errorf("RuleSum: %+v %+v", r, r.Failure)
	}
	for _, name := range []string{"RuleHolds", "RuleLoggedPositive"} {
		if r := results[name]; r.Status != Passed {
			t.Errorf("%s: %+v %+v", name, r, r.Failure)
		}
	}
	// The channel of run stays nil because the search cannot make up a function
	// that returns one. This says nothing about the rule.
	if r := results["RuleClosed"]; r.Status != Unsupported {
		t.Errorf("RuleClosed: %+v %+v", r, r.Failure)
	}
	if r := results["RuleMarker"]; r.Status != Unsupported {
		t.Errorf("RuleMarker: %+v %+v", r, r.Failure)
	}
	if r := results["RuleEndless"]; r.Status != Broken || !r.Failure.Hung || len(r.Call()) > 1000 {
		t.Errorf("RuleEndless: %+v", r)
	}
	if r := results["RuleCanceled"]; r.Status != Broken || !strings.Contains(r.Call(), "cancel()") {
		t.Errorf("RuleCanceled: %+v %+v", r, r.Failure)
	} else if err := r.Save(dir); err != nil {
		t.Error(err)
	} else if out, _ := exec.Command("go", "-C", dir, "test", "./till").CombinedOutput(); !strings.Contains(string(out), "RuleCanceled is false") {
		t.Errorf("the saved test does not fail: %s", out)
	}
	if err := results["RuleSame"].Save(dir); err == nil {
		t.Error("saved a test without the code from outside")
	}
}
