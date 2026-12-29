package try

import (
	"os"
	"os/exec"
	"path/filepath"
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
	}
	// A test answers calls with the same values, so that it fails too.
	if r := results["RuleEndless"]; r.Failure == nil || r.Failure.NotSaved == "" {
		t.Errorf("RuleEndless: %+v", r)
	}
	saved := saveAll(t, dir, "./till", results)
	if len(saved) < 13 {
		t.Errorf("saved only %d tests", len(saved))
	}
	source, err := os.ReadFile(filepath.Join(dir, saved["RuleSame"].Saved))
	if err != nil {
		t.Fatal(err)
	}
	id := strings.TrimSuffix(strings.TrimPrefix(filepath.Base(saved["RuleSame"].Saved), "rulesame_"), "_test.go")
	if got := strings.ReplaceAll(string(source), id, "ID"); got != savedStore {
		t.Errorf("RuleSame is saved as\n%s", got)
	}
}

const savedStore = `package till

import (
	"testing"
)

// Found by vergo try.
func TestRuleSame_ID(t *testing.T) {
	if !RuleSame(&fakeStore1_ID{}) {
		t.Error("RuleSame is false for this input")
	}
}

// fakeStore1_ID answers calls with the values that Vergo made up, in this order.
type fakeStore1_ID struct {
	getCalls int
}

func (fake *fakeStore1_ID) Get(int) (r0 int, r1 error) {
	fake.getCalls++
	switch fake.getCalls {
	case 1:
		return 0, nil
	case 2:
		return 1, nil
	}
	return
}

func (fake *fakeStore1_ID) Item(int) (r0 *Item) {
	return
}

func (fake *fakeStore1_ID) Log(string) {
}
`

// saveAll saves the failures that a test can repeat, and checks that each test
// fails, for the same reason and not because a call panics or does not end.
func saveAll(t *testing.T, dir, pkg string, results map[string]*Result) map[string]*Result {
	t.Helper()
	saved := map[string]*Result{}
	for name, r := range results {
		if r.Failure == nil || r.Failure.NotSaved != "" {
			continue
		}
		if err := r.Save(dir); err != nil {
			t.Error(err)
		} else if r.Failure.NotSaved != "" {
			t.Errorf("%s: %s", name, r.Failure.NotSaved)
		}
		saved[name] = r
	}
	exe := filepath.Join(t.TempDir(), "saved.test.exe")
	if out, err := exec.Command("go", "-C", dir, "test", "-c", "-o", exe, pkg).CombinedOutput(); err != nil {
		t.Fatalf("the saved tests do not compile: %s", out)
	}
	for name, r := range saved {
		// Each test runs alone, because a panic ends the process.
		out, _ := exec.Command(exe, "-test.run", "^Test"+name+"_").CombinedOutput()
		if !strings.Contains(string(out), "--- FAIL: Test"+name+"_") {
			t.Errorf("the saved test of %s does not fail: %s", name, out)
		}
		if r.Failure.Panic == "" && !strings.Contains(string(out), name+" is false for this input") {
			t.Errorf("the saved test of %s fails for another reason: %s", name, out)
		}
	}
	return saved
}

// Code from outside can call a function that it gets, stand behind more than
// one input, and return more code from outside.
func TestSaveFakes(t *testing.T) {
	dir := setup(t, map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.23\n",
		"till/till.go": `package till

import (
	"errors"
	"iter"
	"time"
)

var ErrGone = errors.New("gone")

type Store interface {
	Get(id int) (int, error)
	Next(name string, more ...int) Store
	At() time.Time
	Both(a func(int), b func(string) bool) int
	Chan(c <-chan int, m map[string][]byte, a any, f func(int, ...string) (int, error)) bool
}

type Price func(name string) (cents int)

type Shop struct {
	Store Store
	price Price
	each  iter.Seq[int]
}
`,
		"till/till_test.go": `package till

import (
	"errors"
	"time"
)

func RuleGone(s Store) bool { _, err := s.Get(1); return !errors.Is(err, ErrGone) }
func RuleNext(s Store) bool {
	n := s.Next("a", 1, 2)
	if n == nil { return true }
	x, _ := n.Get(1)
	return x != 7
}
func RuleTwo(a, b Store) bool { x, _ := a.Get(1); y, _ := b.Get(1); return x <= y }
func RuleAt(s Store) bool { return !s.At().Before(s.At()) }
func RuleBoth(s Store) bool {
	n, m := 0, 0
	s.Both(func(x int) { n += x }, func(string) bool { m++; return true })
	s.Both(nil, func(string) bool { m++; return true })
	return n != 5 || m < 2
}
func RuleChan(s Store) bool { return !s.Chan(nil, nil, nil, nil) }
func RulePrice(p Price) bool { return p("a") == p("b") }
func RuleShop(s Shop) bool { return s.price("a") < 9 }
func RuleEach(s Shop) bool { n := 0; for x := range s.each { n += x; if n > 9 { break } }; return n < 8 }
func RuleClock(s Store, t time.Time) bool { return s.At() != t || t.Round(0) == t }
`,
	})
	results := tryAll(t, dir, "example.org/pay/till")
	for name, r := range results {
		if r.Status != Broken {
			t.Errorf("%s: %+v", name, r)
		}
	}
	if saved := saveAll(t, dir, "./till", results); len(saved) != 10 {
		t.Errorf("saved only %d tests", len(saved))
	}
}
