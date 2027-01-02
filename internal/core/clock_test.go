package core_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const clockOrderSource = `package pay

import "time"

func ok(a, b time.Time) bool                     { return a.UnixNano() < b.UnixNano() }
func now() time.Time                             { return time.Now() }
func pair(a, b time.Time) (time.Time, time.Time) { return a, b }
func second(a, b time.Time) time.Time            { return b }
func late(f func() time.Time, t time.Time) (time.Time, time.Time) { return t, f() }

type Span struct{ A, B time.Time }

func deferred() (a, b, c, d time.Time) {
	defer func() { d = now() }()
	defer func(t time.Time) { a, c = t, now() }(now())
	b = now()
	return
}
func times(yield func(time.Time) bool) {
	if !yield(now()) {
		return
	}
	yield(now())
}
`

// Every rule is true if each call of time.Now gives a later time than the last one.
const clockOrderTests = `package pay

import "time"

func RuleArguments(_ bool) bool { return ok(time.Now(), second(now(), time.Now())) }
func RuleNested(_ bool) bool {
	a, b := pair(second(now(), now()), func() time.Time { return now() }())
	return ok(a, b) && ok(b, now())
}
func RuleKeys(_ bool) bool {
	s := Span{B: now(), A: now()}
	l := []time.Time{1: now(), 0: now()}
	return ok(s.B, s.A) && ok(s.A, l[1]) && ok(l[1], l[0])
}
func RuleSwap(_ bool) bool {
	a, b := now(), now()
	a, b = b, a
	return ok(b, a)
}
func RuleDeferred(_ bool) bool {
	a, b, c, d := deferred()
	return ok(a, b) && ok(b, c) && ok(c, d)
}
func RuleLate(_ bool) bool {
	var in time.Time
	a, b := late(func() time.Time { in = now(); return now() }, now())
	return ok(a, in) && ok(in, b)
}
func RuleMapWriter(_ bool) bool {
	m := map[string]int64{}
	add := func(k string, t time.Time) time.Time { m[k] = t.UnixNano(); return now() }
	a, b := pair(now(), add("x", now()))
	return a.UnixNano() < m["x"] && m["x"] < b.UnixNano()
}
func RuleGoto(x bool) bool {
	var b time.Time
	a := now()
	if x {
		goto last
	}
	b = now()
	goto end
last:
	b = now()
	b = now()
end:
	return ok(a, b) && ok(b, now())
}
func RuleShort(x bool) bool {
	var b time.Time
	get := func() bool { b = now(); return true }
	a := now()
	if x && get() {
		return ok(a, b)
	}
	return ok(a, now())
}
func RuleIterator(_ bool) bool {
	a := now()
	b := a
	for t := range times {
		a, b = b, t
	}
	return ok(a, b) && ok(b, now())
}
func RuleSince(_ bool) bool {
	a := now()
	x := time.Since(a)
	return 0 < x && x < time.Since(a) && time.Until(a) > time.Until(a)
}
`

// The order of ClockKeys is that of a run: if the clock follows it, the model
// returns what Go returns.
func TestClockOrder(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.org/pay\n\ngo 1.26\n", "pay.go": clockOrderSource, "pay_test.go": clockOrderTests,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0644); err != nil {
			t.Fatal(err)
		}
	}
	found, _, err := core.LoadRules(dir, nil)
	if err != nil || len(found.Rules) != 11 {
		t.Fatal(len(found.Rules), err)
	}
	digits := regexp.MustCompile(`(\d+)#8 ::`)
	for _, rule := range found.Rules {
		if rule.Program == nil {
			t.Errorf("%s: %+v", rule.Name, rule.Issue)
			continue
		}
		var order []string
		for _, key := range rule.Program.ClockKeys(1000) {
			text := ""
			for _, m := range digits.FindAllStringSubmatch(key, -1) {
				text += m[1] + " "
			}
			order = append(order, text)
		}
		for input := range uint64(2) {
			got, err := core.EvalAnswers(rule.Program, []core.Value{{Word: input}}, 1<<12, func(a core.Answer) core.Value {
				text := ""
				for _, x := range a.Key {
					text += fmt.Sprint(x, " ")
				}
				at := slices.Index(order, text)
				if at < 0 {
					t.Errorf("%s: no place for call %s", rule.Name, text)
				}
				if a.Part != 1 {
					return core.Value{}
				}
				return core.Value{Word: uint64(63_000_000_000 + at)} // seconds
			})
			if err != nil || got[0].Word != 1 {
				t.Errorf("%s(%d) = %v, %v", rule.Name, input, got, err)
			}
		}
	}
}
