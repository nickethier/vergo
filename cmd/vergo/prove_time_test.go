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
	"Time.UTC": "UTC", "Time.Local": "Local", "Time.Nanosecond": "Nanosecond", "Unix": "FromUnix", "UnixMilli": "FromMilli",
	"Time.Add": "Add", "Time.Before": "Before", "Time.Equal": "Equal",
	"Time.In": "In", "Time.Date": "ToDate", "Time.Year": "Year", "Time.Month": "Month", "Time.Day": "Day", "Time.YearDay": "YearDay",
	"Time.Weekday": "Weekday", "Time.Clock": "Clock", "Time.Hour": "Hour", "Time.Minute": "Minute", "Time.Second": "Second",
	"Time.AddDate": "AddDate", "Date": "Date",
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
	names := core.TimeFunctions()
	programs, err := core.LoadTimes("../..", names)
	if err != nil {
		t.Fatal(err)
	}
	for i, name := range names {
		p := programs[i]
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
			sub := programs[slices.Index(names, "Time.Sub")]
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
			if len(head) > len(records) {
				records = head // It also declares what a panic is.
			}
			body = certificate.ReplaceAllString(body, "")
			models[ns] = strings.ReplaceAll(body, "_root_.Callee", "_root_.Source."+ns+".Callee")
		}
		var binders, valid, args []string
		for i, typ := range p.Inputs {
			x := fmt.Sprintf("x%d", i)
			lean, holds := "Int", "InRange"
			if strings.HasPrefix(typ, "record:") {
				lean, holds = structure, "Valid"
			} else if typ == "uint64" {
				lean, holds = "BitVec 64", "" // the address of a time zone
			}
			binders = append(binders, fmt.Sprintf("(%s : %s)", x, lean))
			if holds != "" && !slices.Contains([]string{"before", "after", "equal", "compare"}, short) {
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
	proof := ""
	for _, name := range []string{"source.lean", "dates.lean"} {
		text, err := os.ReadFile("../../stdlib/time/" + name)
		if err != nil {
			t.Fatal(err)
		}
		proof += string(text)
	}
	source := &strings.Builder{}
	source.WriteString("import Lean\n" + records + "\n" + calendarModule.source() + core.TimeDefinitions(structure, true) + "\nset_option linter.unusedVariables false\n")
	for _, ns := range timeNamespaces {
		if models[ns] != "" {
			fmt.Fprintf(source, "namespace Source.%s\n%s\nend Source.%[1]s\n", ns, models[ns])
		}
	}
	facts := strings.ReplaceAll(timeFactsSource+dateFactsSource+proof, "TIME", structure)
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

const dateSource = `package pay

import (
	"errors"
	"slices"
	"time"
)

type Plan struct {
	Name      string
	Start     time.Time
	Months    int
	Canceled  bool
	GraceDays int
}

// DueDate returns the day of the month's bill.
func DueDate(year int, month time.Month, day int) time.Time {
	return time.Date(year, month, day, 0, 0, 0, 0, time.UTC)
}

func StartOfDay(t time.Time) time.Time {
	t = t.UTC()
	return time.Date(t.Year(), t.Month(), t.Day(), 0, 0, 0, 0, time.UTC)
}

func StartOfMonth(t time.Time) time.Time {
	y, m, _ := t.UTC().Date()
	return time.Date(y, m, 1, 0, 0, 0, 0, time.UTC)
}

func IsWeekend(t time.Time) bool {
	d := t.UTC().Weekday()
	return d == time.Saturday || d == time.Sunday
}

func NextBusinessDay(t time.Time) time.Time {
	t = t.UTC().AddDate(0, 0, 1)
	switch t.Weekday() {
	case time.Saturday:
		return t.AddDate(0, 0, 2)
	case time.Sunday:
		return t.AddDate(0, 0, 1)
	}
	return t
}

func NextAt(now time.Time, hour, min int) time.Time {
	now = now.UTC()
	at := time.Date(now.Year(), now.Month(), now.Day(), hour, min, 0, 0, time.UTC)
	if !at.After(now) {
		at = at.AddDate(0, 0, 1)
	}
	return at
}

func (p Plan) Ends() (time.Time, error) {
	if p.Months <= 0 {
		return time.Time{}, errors.New("no months")
	}
	return p.Start.UTC().AddDate(0, p.Months, p.GraceDays), nil
}

func DaysInMonth(year int, month time.Month) int {
	return time.Date(year, month+1, 0, 0, 0, 0, 0, time.UTC).Day()
}

func Launch() time.Time { return time.Date(2024, time.February, 29, 12, 0, 0, 0, time.UTC) }

type Job struct {
	Name string
	At   time.Time
	Loc  *time.Location
}

func (j Job) Local() time.Time { return j.At.In(j.Loc) }

func Has(xs []time.Time, t time.Time) bool { return slices.Contains(xs, t) }
`

const dateTests = `package pay

import "time"

func near(t time.Time) bool { y := t.UTC().Year(); return y > 0 && y < 10000 }

func RuleDueDateKeepsParts(year int, month, day uint8) bool {
	if year < 1 || year > 9999 || month < 1 || month > 12 || day < 1 || day > 28 {
		return true
	}
	t := DueDate(year, time.Month(month), int(day))
	return t.Year() == year && t.Month() == time.Month(month) && t.Day() == int(day)
}
func RuleStartOfDayNotAfter(t time.Time) bool { return !near(t) || !StartOfDay(t).After(t.UTC()) }
func RuleStartOfDayWithin(t time.Time) bool {
	return !near(t) || t.UTC().Sub(StartOfDay(t)) < 24*time.Hour
}
func RuleStartOfMonthIsFirst(t time.Time) bool { return !near(t) || StartOfMonth(t).Day() == 1 }
func RuleNextBusinessDay(t time.Time) bool     { return !near(t) || !IsWeekend(NextBusinessDay(t)) }
func RuleNextAt(now time.Time, hour, min uint8) bool {
	if !near(now) || hour > 23 || min > 59 {
		return true
	}
	t := NextAt(now, int(hour), int(min))
	return t.After(now.UTC()) && t.Hour() == int(hour) && t.Minute() == int(min)
}
func RuleEndsLater(p Plan) bool {
	if !near(p.Start) || p.Months > 1200 || p.GraceDays < 0 || p.GraceDays > 365 {
		return true
	}
	end, err := p.Ends()
	return err != nil || end.After(p.Start.UTC())
}
func RuleDaysInMonth(year int, month uint8) bool {
	if year < 1 || year > 9999 || month < 1 || month > 12 {
		return true
	}
	d := DaysInMonth(year, time.Month(month))
	return d >= 28 && d <= 31
}
func RuleLaunchDay(n int) bool { return Launch().AddDate(0, 0, 7*(n%100)).Weekday() == time.Thursday }
func RuleLaunchParts(p Plan) bool {
	return Launch().Day() == 29 && Launch().Month() == time.February && Launch().YearDay() == 60
}
func RuleYearDay(t time.Time) bool { d := t.UTC().YearDay(); return d >= 1 && d <= 366 }
func RuleFalseDayKept(year int, month, day uint8) bool {
	if year < 1 || year > 9999 || month < 1 || month > 12 || day < 1 || day > 31 {
		return true
	}
	return DueDate(year, time.Month(month), int(day)).Day() == int(day)
}
func RuleFalseMonthAdds(t time.Time) bool {
	return !near(t) || t.UTC().AddDate(0, 1, 0).Day() == t.UTC().Day()
}

// Go's calendar overflows about 292 billion years from now.
func RuleFalseWeek(t time.Time) bool { return t.UTC().AddDate(0, 0, 7).Weekday() == t.UTC().Weekday() }

// Only the location says which day it is, and it can be any time zone.
func RuleFalseLocalDay(t time.Time) bool { return t.Day() == t.UTC().Day() }

func RuleSame(a, b time.Time) bool             { return a != b || a.Equal(b) }
func RuleHas(xs []time.Time, t time.Time) bool { return !Has(xs, t) || len(xs) > 0 }
func RuleLocal(j Job) bool {
	return j.Loc == nil || j.Local().Equal(j.At) && j.Local().Location() == j.Loc
}
`

func TestDateRules(t *testing.T) { proveRules(t, dateSource, dateTests, 18) }

const zoneSource = `package pay

import "time"

func SameDay(a, b time.Time) bool { return a.Year() == b.Year() && a.YearDay() == b.YearDay() }

func InWindow(t time.Time, loc *time.Location, start, end time.Duration) bool {
	if loc == nil {
		loc = time.UTC
	}
	t = t.In(loc)
	d := time.Duration(t.Hour())*time.Hour + time.Duration(t.Minute())*time.Minute + time.Duration(t.Second())*time.Second
	return d >= start && d < end
}

func Quiet(t time.Time, from, to int) bool {
	h := t.Hour()
	if from <= to {
		return h >= from && h < to
	}
	return h >= from || h < to
}

func StartOfDay(t time.Time) time.Time {
	y, m, d := t.Date()
	return time.Date(y, m, d, 0, 0, 0, 0, t.Location())
}

func Next(t time.Time, hour int) time.Time {
	n := time.Date(t.Year(), t.Month(), t.Day(), hour, 0, 0, 0, t.Location())
	if !n.After(t) {
		n = n.AddDate(0, 0, 1)
	}
	return n
}
`

const zoneTests = `package pay

import "time"

func RuleSameDaySelf(t time.Time) bool   { return SameDay(t, t) }
func RuleSameDayBoth(a, b time.Time) bool { return SameDay(a, b) == SameDay(b, a) }
func RuleWholeDay(t time.Time, loc *time.Location) bool {
	return InWindow(t, loc, 0, 24*time.Hour)
}
func RuleTwoWindows(t time.Time, loc *time.Location) bool {
	return InWindow(t, loc, 0, 9*time.Hour) != InWindow(t, loc, 9*time.Hour, 24*time.Hour)
}
func RuleQuiet(t time.Time) bool { return Quiet(t, 22, 6) != Quiet(t, 6, 22) }
func RuleDateParts(t time.Time) bool {
	y, m, d := t.Date()
	h, min, s := t.Clock()
	return y == t.Year() && m == t.Month() && d == t.Day() && h == t.Hour() && min == t.Minute() && s == t.Second()
}
func RuleRanges(t time.Time) bool {
	return t.Weekday() >= 0 && t.Weekday() <= 6 && t.Day() >= 1 && t.Day() <= 31 && t.YearDay() >= 1 && t.In(time.Local).Hour() < 24
}
func RuleSameMoment(a, b time.Time, loc *time.Location) bool {
	if loc == nil || !a.In(loc).Equal(b.In(loc)) {
		return true
	}
	y, m, d := a.In(loc).Date()
	z, n, e := b.In(loc).Date()
	return y == z && m == n && d == e && a.In(loc).Hour() == b.In(loc).Hour()
}
func RuleStartKeepsZone(t time.Time) bool { return StartOfDay(t).Location() == t.Location() }
func RuleNextKeepsZone(t time.Time, hour int) bool {
	return Next(t, hour).Location() == t.Location() && Next(t, hour).Nanosecond() == 0
}
func RuleGivenUTC(t time.Time) bool { return t.Location() != time.UTC || t.Hour() == t.UTC().Hour() }
func RuleStartUTC(t time.Time) bool {
	return t.Location() != time.UTC || t.Year() < 1 || t.Year() > 9999 || !StartOfDay(t).After(t.UTC())
}

// These depend on the time zone.
func RuleFalseLocalHour(t time.Time) bool { return t.Hour() == t.UTC().Hour() }
func RuleFalseMidnight(t time.Time) bool  { return StartOfDay(t).Hour() == 0 }
func RuleFalseStart(t time.Time) bool     { return !StartOfDay(t).After(t.In(t.Location())) }
func RuleFalseTwoZones(t time.Time, a, b *time.Location) bool {
	return a == nil || b == nil || t.In(a).Weekday() == t.In(b).Weekday()
}
func RuleFalseLater(a, b time.Time, loc *time.Location) bool {
	return loc == nil || !a.In(loc).Before(b.In(loc)) || a.In(loc).Year() <= b.In(loc).Year()
}
`

func TestZoneRules(t *testing.T) { proveRules(t, zoneSource, zoneTests, 17) }

const scheduleSource = `package pay

import (
	"slices"
	"time"
)

type Hours struct {
	Days        []time.Weekday
	Open, Close int
	Zone        *time.Location
}

func (h Hours) IsOpen(t time.Time) bool {
	if h.Zone != nil {
		t = t.In(h.Zone)
	}
	if !slices.Contains(h.Days, t.Weekday()) {
		return false
	}
	return t.Hour() >= h.Open && t.Hour() < h.Close
}

type Schedule struct{ Minutes, Hours, Days []int }

func (s Schedule) Runs(t time.Time) bool {
	return slices.Contains(s.Minutes, t.Minute()) && slices.Contains(s.Hours, t.Hour()) &&
		(len(s.Days) == 0 || slices.Contains(s.Days, t.Day()))
}

func AtNight(ts []time.Time) (n int) {
	for _, t := range ts {
		if h, _, _ := t.Clock(); h < 6 {
			n++
		}
	}
	return n
}

func Dues(start time.Time, n int) []time.Time {
	var out []time.Time
	for i := 0; i < n; i++ {
		out = append(out, start.UTC().AddDate(0, i, 0))
	}
	return out
}
`

const scheduleTests = `package pay

import "time"

func RuleClosedWithoutDays(h Hours, t time.Time) bool { return len(h.Days) > 0 || !h.IsOpen(t) }
func RuleOpenHours(h Hours, t time.Time) bool {
	return !h.IsOpen(t) || h.Open < 24 && h.Close > 0
}
func RuleHourExists(s Schedule, t time.Time) bool {
	return !s.Runs(t) || len(s.Hours) != 1 || s.Hours[0] >= 0 && s.Hours[0] < 24
}
func RuleDayExists(s Schedule, t time.Time) bool {
	return !s.Runs(t) || len(s.Days) != 1 || s.Days[0] >= 1 && s.Days[0] <= 31
}
func RuleAtNight(ts []time.Time) bool           { return AtNight(ts) >= 0 && AtNight(ts) <= len(ts) }
func RuleDues(start time.Time, n uint8) bool    { return len(Dues(start, int(n))) == int(n) }
func RuleFalseHour(h Hours, t time.Time) bool   { return !h.IsOpen(t) || h.Open < 23 }
func RuleFalseDay(s Schedule, t time.Time) bool { return !s.Runs(t) || len(s.Days) != 1 || s.Days[0] < 31 }
`

func TestScheduleRules(t *testing.T) { proveRules(t, scheduleSource, scheduleTests, 8) }
