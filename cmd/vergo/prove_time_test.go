package main

import (
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// The source proof is about the models that rules would use without the short
// definitions. It does not need the certificates that relate a model to the IR.
var certificate = regexp.MustCompile(`(?s)-- Agreement certificate.*?\ntheorem implementation_eq_interpreted[^\n]*\n`)

// timeNamespaces holds the models under the names that stdlib/time/source.lean uses. Sub
// calls Add, Before and Equal, so its model has theirs.
var timeNamespaces = map[string]string{
	"Time.Sub": "Sub", "Time.After": "After", "Time.Compare": "Compare", "Time.IsZero": "IsZero",
	"Time.Unix": "ToUnix", "Time.UnixMilli": "ToMilli", "Time.UnixMicro": "ToMicro", "Time.UnixNano": "ToNano",
	"Time.UTC": "UTC", "Unix": "FromUnix", "UnixMilli": "FromMilli",
	"Time.Add": "Add", "Time.Before": "Before", "Time.Equal": "Equal",
}

var calledBySub = map[string]int{"Time.Add": 3, "Time.Equal": 4, "Time.Before": 5}

// Rules replace the functions of package time by the short definitions in
// Times.lean. This proves, for every valid time (and for the comparisons, every time),
// that the source of the selected Go release computes the same. A release that changes one of these functions fails
// here, and rules then use the model of its source.
func TestTimeSource(t *testing.T) {
	requireLeanForVerify(t)
	const structure = "GoRecords.«Time»"
	models, records := map[string]string{}, ""
	var claims, proofs []string
	for _, name := range core.TimeFunctions() {
		p, err := core.Load("../..", "time", name)
		if err != nil {
			t.Fatal(err)
		}
		short := core.ShortTime(p)
		if short == "" {
			t.Errorf("%s has changed, so rules cannot use its short definition", name)
			continue
		}
		ns, ok := timeNamespaces[name]
		if !ok {
			t.Fatalf("no proof for %s", name)
		}
		model := "Source." + ns
		if i, ok := calledBySub[name]; ok {
			sub, err := core.Load("../..", "time", "Time.Sub")
			if err != nil {
				t.Fatal(err)
			}
			if core.ShortTime(sub.Callees[i]) != short {
				t.Fatalf("Time.Sub does not call %s", name)
			}
			model = "Source.Sub." + core.CalleeNamespace(i)
		} else {
			text, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			head, body, ok := strings.Cut(text, "\nnamespace Callee0\n")
			if i := strings.Index(text, "\ndef indexLimit"); !ok || i >= 0 && i < len(head) {
				head, body = text[:i], text[i:]
			} else {
				body = "\nnamespace Callee0\n" + body
			}
			records = head
			body = certificate.ReplaceAllString(body, "")
			models[ns] = strings.ReplaceAll(body, "_root_.Callee", "_root_.Source."+ns+".Callee")
		}
		var binders, valid, args []string
		for i, typ := range p.Inputs {
			x := fmt.Sprintf("x%d", i)
			lean, holds := "Int", "InRange"
			if strings.HasPrefix(typ, "record:") {
				lean, holds = structure, "Valid"
			}
			binders = append(binders, fmt.Sprintf("(%s : %s)", x, lean))
			if !slices.Contains([]string{"before", "after", "equal", "compare"}, short) {
				valid = append(valid, fmt.Sprintf("Vergo.Time.%s %s → ", holds, x))
			}
			args = append(args, x)
		}
		claims = append(claims, fmt.Sprintf("(∀ %s, %s%s.implementation %s = Vergo.Time.%s %[4]s)",
			strings.Join(binders, " "), strings.Join(valid, ""), model, strings.Join(args, " "), short))
		proofs = append(proofs, "Source."+ns+".proved")
	}
	if t.Failed() {
		return
	}
	proof, err := os.ReadFile("../../stdlib/time/source.lean")
	if err != nil {
		t.Fatal(err)
	}
	source := &strings.Builder{}
	source.WriteString(records + "\n" + core.TimeDefinitions(structure) + "\nset_option linter.unusedVariables false\n")
	for _, ns := range timeNamespaces {
		if models[ns] != "" {
			fmt.Fprintf(source, "namespace Source.%s\n%s\nend Source.%[1]s\n", ns, models[ns])
		}
	}
	facts := strings.ReplaceAll(timeFactsSource+string(proof), "TIME", structure)
	// Run also checks that the proofs use nothing but Lean's standard axioms.
	_, out, err := check.Run(source.String() + facts + fmt.Sprintf("\ntheorem checked :\n  %s :=\n  ⟨%s⟩\n#print axioms checked\n",
		strings.Join(claims, " ∧\n  "), strings.Join(proofs, ", ")))
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

const timeSource = `package pay

import (
	"errors"
	"slices"
	"time"
)

type Session struct {
	User  string
	Until time.Time
}

type Request struct {
	Session *Session
	Tries   int
}

func Expired(now, issued time.Time, ttl time.Duration) bool { return now.Sub(issued) > ttl }

func Deadline(start time.Time, d time.Duration) time.Time { return start.Add(d) }

func Before(a, b time.Time) bool { return a.Before(b) }

func Live(r *Request, now time.Time) bool {
	return r != nil && r.Session != nil && now.Before(r.Session.Until)
}

func Open(user string, now time.Time, ttl time.Duration) (*Session, error) {
	if user == "" {
		return nil, errors.New("no user")
	}
	return &Session{User: user, Until: now.Add(ttl)}, nil
}

func Ended(times []time.Time, now time.Time) int {
	n := 0
	for _, t := range times {
		if t.Before(now) {
			n++
		}
	}
	return n
}

func Seconds(t time.Time) int64 { return t.Unix() }

type Log struct {
	Name string
	At   []time.Time
}

func (l Log) Newest() (newest time.Time) {
	for i, t := range l.At {
		if i == 0 || newest.Before(t) {
			newest = t
		}
	}
	return newest
}

func Ordered(times []time.Time) bool { return slices.IsSortedFunc(times, time.Time.Compare) }

func Known(times []time.Time, t time.Time) bool {
	_, ok := slices.BinarySearchFunc(times, t, time.Time.Compare)
	return ok
}

func FromSeconds(s int64) time.Time { return time.Unix(s, 0) }

`

const timeTests = `package pay

import "time"

const longAgo, farAhead = 0, 1 << 40 // in seconds since 1970

func RuleOneIsFirst(a, b time.Time) bool { return !(Before(a, b) && Before(b, a)) }

func RuleFalseBeforeIsTransitive(a, b, c time.Time) bool {
	return !(Before(a, b) && Before(b, c)) || Before(a, c)
}

func RuleAddThenSub(t time.Time, s int64) bool {
	if s < 0 || s > 1000000 || Seconds(t) < longAgo || Seconds(t) > farAhead {
		return true
	}
	d := time.Duration(s) * time.Second
	return Deadline(t, d).Sub(t) == d
}

func RuleFalseAddThenSub(t time.Time, d time.Duration) bool { return Deadline(t, d).Sub(t) == d }

func RuleDeadlineLater(t time.Time, d time.Duration) bool {
	if d <= 0 || Seconds(t) < longAgo || Seconds(t) > farAhead {
		return true
	}
	return Deadline(t, d).After(t)
}

func RuleFalseDeadlineLater(t time.Time, d time.Duration) bool { return d <= 0 || Deadline(t, d).After(t) }

func RuleExpires(now time.Time, ttl time.Duration) bool { return Expired(now, now, ttl) == (ttl < 0) }

func RuleLiveIsBefore(r *Request, now time.Time) bool {
	return !Live(r, now) || r.Session.Until.After(now)
}

func RuleOpenKeepsUser(user string, now time.Time, ttl time.Duration) bool {
	s, err := Open(user, now, ttl)
	return err != nil || s.User == user
}

func RuleSecondsRoundTrip(s int64) bool {
	return s < longAgo || s > farAhead || Seconds(FromSeconds(s)) == s
}

func RuleUTCSameOrder(t, u time.Time) bool {
	return t.UTC().Before(u.UTC()) == (u.UTC().Compare(t.UTC()) > 0)
}

// A monotonic reading can disagree with the wall clock that UTC keeps.
func RuleFalseUTCKeepsOrder(t, u time.Time) bool { return t.UTC().Before(u.UTC()) == t.Before(u) }

func RuleZeroStaysZero(t time.Time) bool { return t.IsZero() == t.UTC().IsZero() }


func RuleEndedFits(times []time.Time, now time.Time) bool { return Ended(times, now) <= len(times) }

func RuleOrderedNeighbours(times []time.Time, i int) bool {
	return !Ordered(times) || i < 1 || i >= len(times) || !times[i].Before(times[i-1])
}

// Not true for times of which only some have a monotonic reading.
func RuleFalseOrderedAll(times []time.Time, i, j int) bool {
	return !Ordered(times) || i < 0 || j <= i || j >= len(times) || !times[j].Before(times[i])
}

func RuleKnownNeedsTimes(times []time.Time, t time.Time) bool { return !Known(times, t) || len(times) > 0 }

func RuleNewestOfNone(l Log) bool { return len(l.At) > 0 || l.Newest().IsZero() }

func RuleFalseNewest(l Log, i int) bool { return i < 0 || i >= len(l.At) || !l.At[i].After(l.Newest()) }

func RuleMilliseconds(t time.Time) bool {
	return Seconds(t) < longAgo || Seconds(t) > farAhead || t.UnixMilli()/1000 == t.Unix()
}
`

func TestTimeRules(t *testing.T) { proveRules(t, timeSource, timeTests, 20) }
