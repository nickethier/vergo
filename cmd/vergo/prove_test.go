package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

const ruleSource = `package pay

import "errors"

func Withdraw(balance, n uint64) (uint64, error) {
	if n > balance {
		return balance, errors.New("insufficient funds")
	}
	return balance - n, nil
}

type Quota struct{ Limit, Used uint64 }

func (q Quota) Take(n uint64) (Quota, bool) {
	if q.Used > q.Limit || n > q.Limit-q.Used {
		return q, false
	}
	q.Used += n
	return q, true
}

func Clamp(x, lo, hi int) int { return min(max(x, lo), hi) }

func Percent(cents uint32, percent uint8) uint64 { return uint64(cents) * uint64(percent) / 100 }

func Page(n, size int) int {
	if size <= 0 {
		return 0
	}
	return n / size
}

func At(p []int, i int) (int, bool) {
	if i < 0 || i >= len(p) {
		return 0, false
	}
	return p[i], true
}

func Sum(p []int) (n int) {
	for _, x := range p {
		n += x
	}
	return n
}
`

const ruleTests = `package pay

func RuleTake(q Quota, n uint64) bool {
	_, ok := q.Take(n)
	return q.Used > q.Limit || ok == (n <= q.Limit-q.Used)
}
func RuleTaken(q Quota, n uint64) bool { r, ok := q.Take(n); return !ok || r.Used == q.Used+n }
func RuleClamp(x, lo, hi int) bool {
	r := Clamp(x, lo, hi)
	return lo > hi || lo <= r && r <= hi
}
func RulePercent(c uint32, p uint8) bool { return p > 100 || Percent(c, p) <= uint64(c) }
func RuleRefuse(b, n uint64) bool        { _, err := Withdraw(b, n); return (err != nil) == (n > b) }
func RulePage(n, size int) bool          { return n < 0 || Page(n, size) >= 0 && Page(n, size) <= n }
func RuleAt(p []int, i int) bool         { v, ok := At(p, i); return !ok || v == p[i] }
func RuleSum(p []int) bool               { return len(p) != 0 || Sum(p) == 0 }
func RuleTwice(p []int) bool             { return Sum(p) == Sum(p) }
func RuleNil(q *Quota, p []int) bool     { return q == nil || len(p) != 0 || Sum(p) == 0 }
func RuleHeld(p [][]int) bool            { return len(p) != 1 || len(p[0]) != 0 || Sum(p[0]) == 0 }
func RuleSelf(x, y uint64) bool          { return x&y <= x }
func RuleEmpty(q Quota, n uint64) bool   { _, ok := q.Take(n); return ok || !ok }

// These are false for one input each, at the edge of the type.
func RuleFalse(q Quota) bool   { r, _ := q.Take(1); return r.Limit != 1<<64-1 }
func RuleFalseInt(x int) bool  { return Clamp(x, x, x) != -1<<63 }
func RuleFalseByte(x int8) bool { return Percent(100, uint8(x)) != 127 }
func RulePanics(p []int, i int) bool { return i < 0 || p[i] == p[i] }
`

func ruleModule(t *testing.T) {
	t.Helper()
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": ruleSource, "pay_test.go": ruleTests,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
}

func TestVerifyRules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	ruleModule(t)
	var report provedReport
	if err := json.Unmarshal(moduleJSON(t, "rule_broken", "verify", "./..."), &report); err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"RuleTake": "proved", "RuleTaken": "proved rule_can_wrap", "RuleClamp": "proved", "RulePercent": "proved",
		"RulePage": "proved", "RuleRefuse": "proved", "RuleAt": "proved", "RuleSum": "proved", "RuleTwice": "proved",
		"RuleNil": "proved", "RuleHeld": "blocked unsupported_rule",
		"RuleSelf": "proved rule_ignores_code", "RuleEmpty": "proved rule_always_true",
		"RuleFalse": "broken", "RuleFalseInt": "broken", "RuleFalseByte": "broken", "RulePanics": "broken",
	}
	if len(report.Rules) != len(want) {
		t.Errorf("%d rules, want %d", len(report.Rules), len(want))
	}
	for _, r := range report.Rules {
		got := r.Status
		if r.Reason != nil {
			got += " " + r.Reason.Code
		}
		for _, w := range r.Warnings {
			got += " " + w.Code
		}
		if got != want[r.Name] {
			t.Errorf("%s: %s, want %s (%+v)", r.Name, got, want[r.Name], r.Reason)
		}
		if r.Seconds != r.LeanTime.Round(10*time.Millisecond).Seconds() || (r.Seconds > 0) != (r.Status == ruleProved) {
			t.Errorf("%s: %s after %v seconds of Lean", r.Name, r.Status, r.Seconds)
		}
	}
	moduleJSON(t, "", "verify", "-run", "^RuleTake$")
	moduleJSON(t, "rule_not_proved", "verify", "-run", "^RuleHeld$")

	if err := os.WriteFile("bad_test.go", []byte("package pay\n\nfunc RuleBad() bool { return true }\n"), 0644); err != nil {
		t.Fatal(err)
	}
	report = provedReport{}
	if err := json.Unmarshal(moduleJSON(t, "invalid_rule", "verify", "./..."), &report); err != nil {
		t.Fatal(err)
	}
	if len(report.Errors) != 1 || !strings.HasPrefix(report.Errors[0].Message, "RuleBad: ") || report.Errors[0].Location == nil {
		t.Errorf("the invalid rule is not named: %+v", report.Errors)
	}
}

// The search for a failing input normally runs first. Without it, Lean must
// reject the false rules by itself, and for want of a proof rather than
// because of an error in the generated modules.
func TestFalseRulesAreNotProved(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	ruleModule(t)
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	n := 0
	for _, rule := range found.Rules {
		if !strings.HasPrefix(rule.Name, "RuleFalse") && rule.Name != "RulePanics" {
			continue
		}
		n++
		var r provedRule
		r.prove(rule)
		if r.Status != ruleUnproved || r.Reason.Code != "no_automatic_proof" {
			t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
		}
	}
	if n != 4 {
		t.Fatalf("checked %d rules", n)
	}
}

// Rules whose proofs need facts about products, quotients, wrapping and bit
// masks. Each false rule is a true one with the code or the bound changed.
const arithmeticSource = `package pay

func Discount(cents, percent int64) int64 {
	if percent < 0 {
		percent = 0
	}
	if percent > 100 {
		percent = 100
	}
	return cents - cents*percent/100
}

func DiscountTo101(cents, percent int64) int64 {
	if percent < 0 {
		percent = 0
	}
	if percent > 101 {
		percent = 101
	}
	return cents - cents*percent/100
}

func Share(total, part, whole uint32) uint32 {
	if whole == 0 || part > whole {
		return 0
	}
	return uint32(uint64(total) * uint64(part) / uint64(whole))
}

func ShareUnchecked(total, part, whole uint32) uint32 {
	if whole == 0 {
		return 0
	}
	return uint32(uint64(total) * uint64(part) / uint64(whole))
}

func Slot(i, n int) int {
	if n <= 0 {
		return 0
	}
	r := i % n
	if r < 0 {
		r += n
	}
	return r
}

func SlotNegative(i, n int) int {
	if n <= 0 {
		return 0
	}
	return i % n
}

func Chunks(n, size uint64) uint64 {
	if size == 0 {
		return 0
	}
	c := n / size
	if n%size != 0 {
		c++
	}
	return c
}

func AlignUp(n uint64) uint64 { return (n + 7) &^ 7 }

func Pack(hi, lo uint32) uint64 { return uint64(hi)<<32 | uint64(lo) }
`

const arithmeticTests = `package pay

func RuleDiscount(cents int32, percent int64) bool {
	d := Discount(int64(cents), percent)
	return cents < 0 || d >= 0 && d <= int64(cents)
}
func RuleDiscountOrder(cents int32, p, q uint8) bool {
	return cents < 0 || p > q || Discount(int64(cents), int64(p)) >= Discount(int64(cents), int64(q))
}
func RuleShare(total, part, whole uint32) bool { return Share(total, part, whole) <= total }
func RuleSlot(i, n int) bool                   { return n <= 0 || Slot(i, n) >= 0 && Slot(i, n) < n }
func RuleChunks(n, size uint32) bool {
	return size == 0 || Chunks(uint64(n), uint64(size))*uint64(size) >= uint64(n)
}
func RuleAlignUp(n uint32) bool   { return AlignUp(uint64(n)) >= uint64(n) && AlignUp(uint64(n))%8 == 0 }
func RulePack(hi, lo uint32) bool { return uint32(Pack(hi, lo)>>32) == hi && uint32(Pack(hi, lo)) == lo }

func RuleFalseDiscountWraps(cents, percent int64) bool {
	return cents < 0 || Discount(cents, percent) >= 0
}
func RuleFalseDiscountTo101(cents int32, percent int64) bool {
	return cents < 0 || DiscountTo101(int64(cents), percent) >= 0
}
func RuleFalseDiscountOrder(cents int32, p, q uint8) bool {
	return cents < 0 || p >= q || Discount(int64(cents), int64(p)) > Discount(int64(cents), int64(q))
}
func RuleFalseShareUnchecked(total, part, whole uint32) bool {
	return ShareUnchecked(total, part, whole) <= total
}
func RuleFalseShareLess(total, part, whole uint32) bool {
	return total == 0 || Share(total, part, whole) < total
}
func RuleFalseSlotNegative(i, n int) bool { return n <= 0 || SlotNegative(i, n) >= 0 }
func RuleFalseChunksExact(n, size uint32) bool {
	return size == 0 || Chunks(uint64(n), uint64(size))*uint64(size) == uint64(n)
}
func RuleFalseAlignUpWraps(n uint64) bool { return AlignUp(n) >= n }
func RuleFalseAlignUp16(n uint32) bool    { return AlignUp(uint64(n))%16 == 0 }
func RuleFalsePack(hi, lo uint32) bool    { return uint32(Pack(hi, lo)) == hi }
`

func TestArithmeticRules(t *testing.T) {
	proveRules(t, arithmeticSource, arithmeticTests, 17)
}

// proveRules checks that Lean proves every rule except those whose names start
// with RuleFalse. It skips the search for a failing input, so that Lean has to
// reject the false rules by itself.
func proveRules(t *testing.T, source, tests string, n int) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": source, "pay_test.go": tests,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != n {
		t.Fatalf("%d rules", len(found.Rules))
	}
	var wg sync.WaitGroup
	slots := make(chan struct{}, min(4, max(1, runtime.NumCPU()-1)))
	for _, rule := range found.Rules {
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			var r provedRule
			r.prove(rule)
			assumes := strings.Contains(strings.Join(r.Assumptions, "\n"), shortStringsAssumption)
			if want := splitsStrings(rule.Program) || strings.HasSuffix(rule.Name, "NoLimit"); r.Status == ruleProved && assumes != want {
				t.Errorf("%s: assumes that strings are short: %v", rule.Name, assumes)
			}
			assumes = strings.Contains(strings.Join(r.Assumptions, "\n"), shortSlicesAssumption)
			if r.Status == ruleProved && assumes != strings.HasSuffix(rule.Name, "ShortSlices") {
				t.Errorf("%s: assumes that slices are short: %v", rule.Name, assumes)
			}
			assumes = strings.Contains(strings.Join(r.Assumptions, "\n"), timeOrderAssumption)
			warned := slices.Contains(r.Warnings, checkWarning{"time_order", timeOrderWarning})
			if warned != assumes || warned && r.Status != ruleProved {
				t.Errorf("%s: time_order warning %v, assumption %v, status %s", rule.Name, warned, assumes, r.Status)
			}
			if r.Status == ruleProved && assumes != strings.Contains(rule.Name, "TimeOrder") {
				t.Errorf("%s: assumes an order of times: %v", rule.Name, assumes)
			}
			if !strings.HasPrefix(rule.Name, "RuleFalse") {
				if r.Status != ruleProved {
					t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
				}
			} else if limit := rule.Program.HasLongBlock() && r.Status == ruleUnproved && r.Reason.Code == "step_limit"; !limit && (r.Status != ruleUnproved || r.Reason.Code != "no_automatic_proof") {
				t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
			}
		})
	}
	wg.Wait()
}

// Lean's kernel cannot follow every proof that a tactic finds about the sign bit
// of a floating-point number. That is no error in Vergo. RuleFalseSize is true,
// but stays unproved for this reason.
func TestKernelLimit(t *testing.T) {
	proveRules(t, `package pay

func Refund(x float64) []float64          { return []float64{x, -x} }
func Flip(x float64) (float64, float64) { return -x, x }
func Size(x float64) float64 {
	if x < 0 {
		return -x
	}
	return x
}
`, `package pay

func RuleRefund(x float64) bool    { return x != x || Refund(x)[1] == -x && Refund(x)[0] == x }
func RuleFlip(x float64) bool      { a, b := Flip(x); return x != x || a == -b }
func RuleFalseSize(x float64) bool { return x != x || Size(-x) == Size(x) }
`, 3)
}

func TestVerifyRulesWithoutLean(t *testing.T) {
	ruleModule(t)
	goTool, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	bin := t.TempDir()
	if err := os.Symlink(goTool, bin+"/go"); err != nil {
		t.Skip(err)
	}
	t.Setenv("PATH", bin)
	moduleJSON(t, "lean_unavailable", "verify", "./...")
	moduleJSON(t, "invalid_arguments", "status", "./...")
	moduleJSON(t, "manifest_missing", "verify")
}

func TestRuleContract(t *testing.T) {
	ruleModule(t)
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	contracts := map[string]string{}
	for _, rule := range found.Rules {
		if rule.Status != core.RuleReady {
			continue
		}
		_, in, err := renderInterfaces([]*core.Program{rule.Program}, "auto", false)
		if err != nil {
			t.Fatal(err)
		}
		built, _ := ruleContract(in.Functions[0], ruleRestrictions{}, clockReadings{})
		contracts[rule.Name] = built.source
	}
	for name, parts := range map[string][]string{
		"RuleTake":      {"∀ (q : GoRecords.«Quota») (n : BitVec 64),\n  implementation q n = true"},
		"RulePercent":   {"(0 ≤ c ∧ c ≤ 4294967295) →", "(0 ≤ p ∧ p ≤ 255) →"},
		"RuleFalseByte": {"(-128 ≤ x ∧ x ≤ 127) →"},
		"RuleAt":        {"(p.length : Int) ≤ 9223372036854775807", "∀ vergo_x0 ∈ p, -9223372036854775808 ≤ vergo_x0", "= .done true"},
		"RuleSum":       {"∃ fuel, implementation p fuel = .done true"},
	} {
		for _, part := range parts {
			if !strings.Contains(contracts[name], part) {
				t.Errorf("%s: missing %q in\n%s", name, part, contracts[name])
			}
		}
	}
}

const pointerRules = `package pay

func RuleSpend(b *Budget, n int64) bool {
	return b == nil || b.Left < 0 || !b.Spend(n) || b.Left >= 0
}
func RuleNamed(b *Budget, name string) bool {
	if b == nil {
		return true
	}
	b.Name = name
	return b.Is(name) && isNamed(*b, name)
}
func RuleOther(a, b *Budget, n int64) bool {
	if a == nil || b == nil || a == b {
		return true
	}
	before := b.Left
	a.Spend(n)
	return b.Left == before
}
func RuleShare(b *Budget, n int64) bool {
	if b == nil || n == 0 {
		return true
	}
	b.Left = 0
	return b.Share(n) == 0
}
func RuleGuarded(b *Budget, n int64) bool { return n <= 0 || n > 0 || b.Left == 0 }

// Each of these is false for one kind of pointer.
func RuleFalseNil(b *Budget) bool { return b.Left <= 0 || b.Left > 0 }
func RuleFalseShared(a, b *Budget, n int64) bool {
	if a == nil || b == nil {
		return true
	}
	before := b.Left
	a.Spend(n)
	return b.Left == before
}
`

const pointerSource = `package pay

type Budget struct {
	Left int64
	Name string
}

func (b *Budget) Spend(n int64) bool {
	if n <= 0 || n > b.Left {
		return false
	}
	b.Left -= n
	return true
}

func (b *Budget) Is(name string) bool { return b.Name == name }

func (b *Budget) Share(n int64) int64 { return b.Left / n }

func isNamed(b Budget, name string) bool { return b.Name == name }
`

// A rule can take pointers. Its proof covers nil and two pointers to one
// struct, whichever way the model reports a panic.
const newSource = `package pay

type Account struct {
	balance int64
	owner   string
}

func New(balance int64) *Account {
	if balance < 0 {
		return &Account{}
	}
	return &Account{balance: balance, owner: "new"}
}

func Pair(balance int64) (*Account, *Account) { return New(balance), New(balance) }

func (a *Account) Take(n int64) bool {
	if n <= 0 || n > a.balance {
		return false
	}
	a.balance -= n
	return true
}
`

const newRules = `package pay

func RuleInCredit(balance, n int64) bool {
	a := New(balance)
	a.Take(n)
	return a.balance >= 0
}

func RuleApart(balance, n int64) bool {
	a, b := Pair(balance)
	before := b.balance
	a.Take(n)
	return b.balance == before
}

func RuleOwned(balance int64) bool { return balance < 0 || New(balance).owner == "new" }

func RuleFalseShared(balance, n int64) bool {
	a, b := Pair(balance)
	a.Take(n)
	return a.balance == b.balance
}

func RuleFalseForgotten(balance, n int64) bool {
	a := New(balance)
	return !a.Take(n) || a.balance == balance
}

func RuleFalseOwned(balance int64) bool { return New(balance).owner == "new" }
`

// A rule can build what it checks with a constructor. Two results are two
// structs, so a rule that expects them to change together is false.
func TestVerifyNewStructRules(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": newSource, "pay_test.go": newRules,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != 6 {
		t.Fatalf("%d rules", len(found.Rules))
	}
	_, missing := exec.LookPath("lean")
	for _, rule := range found.Rules {
		if rule.Status != core.RuleReady {
			t.Fatalf("%s: %+v", rule.Name, rule.Issue)
		}
		if missing != nil {
			continue
		}
		var r provedRule
		r.prove(rule)
		if wrong := strings.HasPrefix(rule.Name, "RuleFalse"); wrong != (r.Status == ruleUnproved) || wrong && r.Reason.Code != "no_automatic_proof" {
			t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
		}
	}
	if missing == nil {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}

const variableSource = `package shop

import (
	"errors"
	"slices"
)

type plan struct{ seats, price int }

var (
	plans      = map[string]plan{"free": {1, 0}, "team": {25, 90}}
	maxRetries = 5
	errUnknown = errors.New("unknown plan")
	currencies = []string{"USD", "EUR", "GBP", "JPY", "CHF", "CAD", "AUD", "SEK", "NOK", "DKK", "PLN", "CZK"}
	rates      = map[string]int64{"USD": 100, "EUR": 108}
	tiers      = []plan{{1, 5}, {10, 40}, {100, 300}}
	names      = []string{"b", "a"}
)

func canRetry(n int) bool { return n < maxRetries }

func price(name string) (int, error) {
	p, ok := plans[name]
	if !ok {
		return 0, errUnknown
	}
	return p.price, nil
}

func known(code string) bool {
	for _, c := range currencies {
		if c == code {
			return true
		}
	}
	return false
}

func convert(amount int64, from string) (int64, bool) {
	rate, ok := rates[from]
	if !ok || amount < 0 || amount > 1000000 {
		return 0, false
	}
	return amount * rate / 100, true
}

func seats(budget int) int {
	total := 0
	for _, t := range tiers {
		if t.price <= budget {
			total += t.seats
		}
	}
	return total
}

func arrange()          { slices.Sort(names) }
func name(i int) string { return names[i&1] }
`

const variableRules = `package shop

func RuleRetry(n int) bool                    { return !canRetry(n) || n < 5 }
func RulePrice(s string) bool                 { p, err := price(s); return err != nil || p <= 90 }
func RuleKnown(s string) bool                 { return !known(s) || len(s) == 3 }
func RuleConvert(n int64, from string) bool   { v, ok := convert(n, from); return !ok || v >= n }
func RuleSeats(budget int) bool               { return seats(budget) <= 111 }
func RuleFalseKnown(s string) bool            { return !known(s) || s != "CZK" }
func RuleFalsePrice(s string) bool            { p, _ := price(s); return p != 90 }
func RuleNoName(i int) bool                   { return name(i) != "" }
`

// proveShopRules proves every rule of a module, except those named RuleFalse,
// which must stay unproved, and the blocked one. It reports whether Lean ran.
func proveShopRules(t *testing.T, source, rules string, count int, blocked string) bool {
	t.Helper()
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/shop\n\ngo 1.26\n", "shop.go": source, "shop_test.go": rules,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != count {
		t.Fatalf("%d rules", len(found.Rules))
	}
	_, missing := exec.LookPath("lean")
	for _, rule := range found.Rules {
		if ready := rule.Status == core.RuleReady; ready == (rule.Name == blocked) {
			t.Fatalf("%s: %s %+v", rule.Name, rule.Status, rule.Issue)
		} else if !ready || missing != nil {
			continue
		}
		var r provedRule
		r.prove(rule)
		if wrong := strings.HasPrefix(rule.Name, "RuleFalse"); wrong != (r.Status == ruleUnproved) || wrong && r.Reason.Code != "no_automatic_proof" {
			t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
		}
	}
	if missing != nil {
		return false
	}
	return true
}

func TestVerifyVariableRules(t *testing.T) {
	if !proveShopRules(t, variableSource, variableRules, 8, "RuleNoName") {
		return
	}
	moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	root, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	_, text, err := verifyRules(root, []string{"-run", "^RulePrice$"}, nil)
	const want = "These package variables keep the values that they get when the program starts: example.org/shop.errUnknown, example.org/shop.plans."
	if err != nil || !strings.Contains(text, want) {
		t.Errorf("got %v %s", err, text)
	}
}

const mapSource = `package shop

import "strings"

type config struct {
	dev  bool
	port string
}

func fromEnv(env map[string]string) config {
	c := config{dev: env["DEV"] == "1", port: "8080"}
	if p := env["PORT"]; p != "" {
		c.port = p
	}
	return c
}

func mode(env map[string]string) string {
	if env["DEV"] == "1" || strings.HasPrefix(env["MODE"], "dev") {
		return "dev"
	}
	return "prod"
}

type item struct{ price, stock int }

func inStock(items map[string]item, name string) bool { return items[name].stock > 0 }

type set map[string]struct{}

func (s set) has(name string) bool { _, ok := s[name]; return ok }

func (s set) count(names []string) int {
	n := 0
	for _, name := range names {
		if s.has(name) {
			n++
		}
	}
	return n
}

func either(a, b map[string]int, key string) int {
	if v, ok := a[key]; ok {
		return v
	}
	return b[key]
}

func plus(n int, xs []int) int {
	for _, x := range xs {
		n += x
	}
	return n
}
`

const mapRules = `package shop

func RuleNilSlice(n int) bool { return plus(n, nil) == n }

func RulePort(env map[string]string) bool             { return fromEnv(env).port != "" }
func RuleNil(port string) bool                        { return fromEnv(nil) == config{port: "8080"} }
func RuleNew(port string) bool                        { return port == "" || fromEnv(map[string]string{"PORT": port}).port == port }
func RuleMode(env map[string]string) bool             { return !fromEnv(env).dev || mode(env) == "dev" }
func RuleStock(m map[string]item, name string) bool   { _, ok := m[name]; return ok || !inStock(m, name) }
func RuleEmptySet(name string) bool                   { return !set{}.has(name) }
func RuleCount(s set, names []string) bool            { return s.count(names) <= len(names) && set{}.count(names) == 0 }
func RuleSize(s set, name string) bool                { return !s.has(name) || len(s) > 0 }
func RuleEither(a, b map[string]int, key string) bool { _, ok := a[key]; return ok || either(a, b, key) == b[key] }
func RuleFalsePort(env map[string]string) bool        { return fromEnv(env).port == env["PORT"] }
func RuleFalseDev(env map[string]string) bool         { return !fromEnv(env).dev }
func RuleFalseEither(a, b map[string]int, key string) bool { return either(a, b, key) == b[key] }
func RuleIsNil(env map[string]string) bool            { return env != nil || mode(env) == "prod" }
`

func TestVerifyMapRules(t *testing.T) {
	if proveShopRules(t, mapSource, mapRules, 14, "") {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}

const variadicSource = `package shop

type limit struct{ min, max int }

func sum(base int, xs ...int) int {
	for _, x := range xs {
		base += x
	}
	return base
}

func first(names ...string) string {
	for _, n := range names {
		if n != "" {
			return n
		}
	}
	return ""
}

func allowed(x int, limits ...limit) bool {
	for _, l := range limits {
		if x < l.min || x > l.max {
			return false
		}
	}
	return true
}

func size(ns ...int) int {
	if len(ns) == 0 {
		return 16
	}
	return ns[0]
}

func count(xs ...any) int { return len(xs) }
`

const variadicRules = `package shop

func RuleSizeDefault(n int) bool    { return size() == 16 && size(n, 1) == n }
func RuleSizeSpread(ns []int) bool  { return len(ns) == 0 || size(ns...) == ns[0] }
func RuleSumNone(n int) bool        { return sum(n) == n }
func RuleSumTwo(n int) bool         { return sum(n, 1, 2) == n+3 }
func RuleSumFour(a, b int) bool     { return sum(0, a, b, a, b) == 2*a+2*b }
func RuleFirst(a, b string) bool    { return a == "" || first("", a, b) == a }
func RuleAllowed(x, top int) bool   { return !allowed(x, limit{0, 100}, limit{max: top}) || x >= 0 && x <= top }
func RuleFalseFirst(a, b string) bool { return first(a, b) == a }
func RuleFalseSum(a, b int) bool    { return a < 0 || b < 0 || sum(a, b) >= a }
func RuleCount(n int) bool          { return count(n) == 1 }
`

func TestVerifyVariadicRules(t *testing.T) {
	if proveShopRules(t, variadicSource, variadicRules, 10, "") {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}

const mapRangeSource = `package shop

func most(m map[string]uint8) uint8 {
	var best uint8
	for _, v := range m {
		best = max(best, v)
	}
	return best
}

func positive(m map[string]int) bool {
	for _, v := range m {
		if v <= 0 {
			return false
		}
	}
	return true
}

func subset(a, b map[string]bool) bool {
	for k := range a {
		if _, ok := b[k]; !ok {
			return false
		}
	}
	return true
}

func big(m map[int]int) bool {
	for _, v := range m {
		if v > 10 {
			return true
		}
	}
	return false
}

func pick(m map[string]bool) string {
	for k := range m {
		return k
	}
	return ""
}

func active(m map[string]bool) int {
	n := 0
	for _, on := range m {
		if on {
			n++
		}
	}
	return n
}
`

const mapRangeRules = `package shop

func RuleMost(m map[string]uint8, k string) bool { return m[k] <= most(m) }
func RulePositive(m map[string]int, k string) bool {
	v, ok := m[k]
	return !positive(m) || !ok || v > 0
}
func RuleRoot(m map[string]int) bool { return !positive(m) || m["root"] >= 0 }
func RuleSubset(a, b map[string]bool, k string) bool {
	_, inA := a[k]
	_, inB := b[k]
	return !subset(a, b) || !inA || inB
}
func RuleBig(m map[int]int, k int) bool           { return m[k] <= 10 || big(m) }
func RuleActive(m map[string]bool) bool           { return active(m) <= len(m) }
func RuleFalseMost(m map[string]uint8, k string) bool { return m[k] == most(m) }
func RuleFalseActive(m map[string]bool) bool      { return active(m) == len(m) }
func RulePick(m map[string]bool) bool             { return pick(m) == pick(m) }
`

func TestVerifyMapRangeRules(t *testing.T) {
	if proveShopRules(t, mapRangeSource, mapRangeRules, 9, "RulePick") {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}

const mapFieldSource = `package shop

type limit struct {
	max  int
	hard bool
}

type config struct {
	name   string
	labels map[string]string
	limits map[string]limit
}

func (c config) dev() bool { return c.labels["env"] == "dev" }

func (c *config) allows(name string, n int) bool {
	l, ok := c.limits[name]
	return !ok || !l.hard || n <= l.max
}

func (c *config) rename(name string) {
	if _, ok := c.labels["frozen"]; !ok {
		c.name = name
	}
}

func load(env map[string]string) config { return config{name: env["NAME"], labels: env} }

func newConfig(name, env string) *config {
	return &config{name: name, labels: map[string]string{"env": "test", env: "dev"}}
}

func (c *config) label(k, v string) { c.labels[k] = v }

func stage(c *config) string {
	if c == nil {
		return "none"
	}
	return c.labels["env"]
}

func anyDev(cs []*config) bool {
	for _, c := range cs {
		if stage(c) == "dev" {
			return true
		}
	}
	return false
}
`

const mapFieldRules = `package shop

func RuleDev(c config) bool               { return c.dev() == (c.labels["env"] == "dev") }
func RuleNoLabels(name string) bool       { return !config{name: name}.dev() }
func RuleSoft(c config, s string, n int) bool { return c.limits[s].hard || c.allows(s, n) }
func RuleRename(c config, name string) bool {
	before := c.dev()
	c.rename(name)
	return c.dev() == before && (len(c.labels) != 0 || c.name == name)
}
func RuleLoad(env map[string]string) bool { return load(env).dev() == (env["env"] == "dev") }
func RuleNew(name, env string) bool       { return newConfig(name, env).dev() == (env == "env") }
func RuleFalseDev(c config) bool          { return !c.dev() }
func RuleStage(c *config) bool            { return c == nil || stage(c) == c.labels["env"] }
func RuleAnyDev(cs []*config) bool        { return !anyDev(cs) || len(cs) > 0 }
func RuleFalseStage(c *config) bool       { return stage(c) != "" }
func RuleFalseLen(c config) bool          { return len(c.labels) < 2 }
func RuleLabel(c, d config, k string) bool { d.label(k, "a"); return c.labels[k] == "a" }
`

func TestVerifyMapFieldRules(t *testing.T) {
	if proveShopRules(t, mapFieldSource, mapFieldRules, 12, "RuleLabel") {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}

func TestVerifyPointerRules(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": pointerSource, "pay_test.go": pointerRules,
	} {
		if err := os.WriteFile(name, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(".", nil)
	if err != nil {
		t.Fatal(err)
	}
	_, missing := exec.LookPath("lean")
	adapters := map[string]string{"RuleSpend": "direct", "RuleShare": core.MemoryOutcomeAdapter, "RuleGuarded": "panic-outcome"}
	for _, rule := range found.Rules {
		if rule.Status != core.RuleReady {
			t.Fatalf("%s: %+v", rule.Name, rule.Issue)
		}
		_, in, err := renderInterfaces([]*core.Program{rule.Program}, "auto", false)
		if err != nil {
			t.Fatal(err)
		}
		if want := adapters[rule.Name]; want != "" && in.Functions[0].Adapter != want {
			t.Errorf("%s: %s, want %s", rule.Name, in.Functions[0].Adapter, want)
		}
		if contract, err := ruleContract(in.Functions[0], ruleRestrictions{}, clockReadings{}); err != nil || !strings.Contains(contract.source, "ruleHolds (implementation b_id ") && !strings.Contains(contract.source, "ruleHolds (implementation a_id b_id ") {
			t.Errorf("%s: %v\n%s", rule.Name, err, contract.source)
		}
		if missing != nil {
			continue
		}
		var r provedRule
		r.prove(rule)
		if wrong := strings.HasPrefix(rule.Name, "RuleFalse"); wrong != (r.Status == ruleUnproved) || wrong && r.Reason.Code != "no_automatic_proof" {
			t.Errorf("%s: %s %+v", rule.Name, r.Status, r.Reason)
		}
		if r.Status == ruleProved && !strings.Contains(strings.Join(r.Assumptions, "\n"), "behind a rule's pointer input") {
			t.Errorf("%s assumes %q", rule.Name, r.Assumptions)
		}
	}
	if missing == nil {
		moduleJSON(t, "rule_broken", "verify", "-run", "^RuleFalse")
	}
}
