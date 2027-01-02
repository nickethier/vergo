package main

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const clockSource = `package pay

import "time"

// Session stores its end as a whole number.
type Session struct{ End int64 }

func Open(ttl time.Duration) Session { return Session{time.Now().Add(ttl).UnixNano()} }
func (s Session) Ended() bool        { return time.Now().UnixNano() > s.End }

type Token struct{ End time.Time }

func Issue(ttl time.Duration) Token { return Token{time.Now().Add(ttl)} }
func (t Token) Ended() bool         { return !time.Now().Before(t.End) }

func Gap(a, b time.Time) time.Duration { return b.Sub(a) }

// Work returns when it started and ended.
func Work() (start, end time.Time) {
	defer func() { end = time.Now() }()
	start = time.Now()
	return start, start
}

// Late returns the time of a deferred call and then one of the body.
func Late() (deferred, body time.Time) {
	stop := func() { deferred = time.Now() }
	defer stop()
	body = time.Now()
	return body, body
}

// Defers returns the times of an argument of defer, of the body, and of two
// deferred calls, of which the second runs first.
func Defers() (argument, body, last, first time.Time) {
	defer func() { last = time.Now() }()
	defer func(t time.Time) { argument, first = t, time.Now() }(time.Now())
	body = time.Now()
	return
}

// Later calls read after Go has evaluated t.
func Later(read func() time.Time, t time.Time) (time.Time, time.Time) { return t, read() }

type Clock interface{ Now() time.Time }
type Service struct {
	now func() time.Time
}
`

const clockTests = `package pay

import "time"

func RuleLaterNotBefore(_ bool) bool {
	a := time.Now()
	b := time.Now()
	return !b.Before(a) && b.UnixNano() >= a.UnixNano()
}
func RuleThreeInOrder(_ bool) bool {
	a, b, c := time.Now(), time.Now(), time.Now()
	return !b.Before(a) && !c.Before(b) && !c.Before(a)
}
func RuleOldSessionEnded(ago time.Duration) bool {
	return ago <= 0 || Open(-ago).Ended()
}
func RuleOldTokenEnded(ago time.Duration) bool { return ago < 0 || Issue(-ago).Ended() }
func RuleSincePositive(_ bool) bool {
	start := time.Now()
	return time.Since(start) >= 0
}
func RuleArguments(_ bool) bool { return Gap(time.Now(), time.Now()) >= 0 }
func RuleDeferred(_ bool) bool {
	start, end := Work()
	return !end.Before(start)
}
func RuleBranches(early bool) bool {
	var a int64
	if early {
		a = time.Now().UnixNano()
	} else {
		a = time.Now().UnixNano() - 1
	}
	return time.Now().UnixNano() >= a
}
func RuleClosure(_ bool) bool {
	read := func() int64 { return time.Now().UnixNano() }
	a := read()
	return read() >= a
}
func RuleFitsUnixNano(_ bool) bool { return time.Now().UnixNano() >= 0 }

func RuleFalseEarlierBefore(_ bool) bool {
	a := time.Now()
	b := time.Now()
	return !a.Before(b)
}
func RuleFalseNanosReversed(_ bool) bool {
	a, b := time.Now().UnixNano(), time.Now().UnixNano()
	return a >= b
}
func RuleFalseSame(_ bool) bool { return time.Now().Equal(time.Now()) }
func RuleFalseArguments(_ bool) bool { return Gap(time.Now(), time.Now()) <= 0 }
func RuleFalseDeferred(_ bool) bool {
	deferred, body := Late()
	return !body.Before(deferred)
}
func RuleFalseYoungSessionEnded(ago time.Duration) bool { return ago < 0 || Open(-ago).Ended() }
func RuleFalseNewTokenLives(ttl time.Duration) bool     { return ttl <= 0 || !Issue(ttl).Ended() }
func RuleFalseOtherClock(c Clock) bool {
	a := c.Now()
	return c == nil || !c.Now().Before(a)
}
func RuleFalseInputLater(t time.Time) bool { return !time.Now().Before(t) }
func RuleFalseFunction(now func() time.Time) bool {
	s := Service{now}
	a := s.now()
	return !s.now().Before(a)
}
func RuleFalseHelperOrder(_ bool) bool {
	s := Open(0)
	a := time.Now().UnixNano()
	return s.End >= a
}
func RuleFalseLiteralKeys(_ bool) bool {
	l := []time.Time{1: time.Now(), 0: time.Now()}
	return !l[1].Before(l[0])
}
func RuleFalseDeferOrder(_ bool) bool {
	_, _, last, first := Defers()
	return !first.Before(last)
}
func RuleFalseCallback(_ bool) bool {
	t, read := Later(time.Now, time.Now())
	return read.UnixNano() <= t.UnixNano()
}
func RuleFalseGoto(skip bool) bool {
	var b time.Time
	a := time.Now()
	if skip {
		goto last
	}
	b = time.Now()
	goto end
last:
	b = time.Now()
end:
	return !a.Before(b)
}
func RuleFalseManyCalls(_ bool) bool {
	a, b, c, d := Defers()
	e, f, g, h := Defers()
	return a.Equal(h) && b.Equal(g) && c.Equal(f) && d.Equal(e)
}
`

func TestClockRules(t *testing.T) { proveRules(t, clockSource, clockTests, 26) }

// The premise is about calls of time.Now that one run can reach, in the order of a
// run.
func TestClockPremises(t *testing.T) {
	got := strings.Join(clockReadings{[]string{"a", "b"}, true}.premises(), "\n")
	want := firstNano + " ≤ Vergo.Time.total a\nVergo.Time.total a ≤ " + lastNano + "\n" +
		firstNano + " ≤ Vergo.Time.total b\nVergo.Time.total b ≤ " + lastNano + "\n" +
		"Vergo.Time.total a ≤ Vergo.Time.total b\nVergo.Time.compare a b ≤ 0"
	if got != want {
		t.Fatal(got)
	}
	root := core.RenderInterface{Adapter: "direct"}
	if _, err := ruleContract(root, ruleRestrictions{clock: true}, clockReadings{}); err == nil {
		t.Fatal("a contract without the premise that it asks for")
	}
}
