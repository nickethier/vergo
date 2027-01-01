# Milestone 129 — Dates in UTC
Historical, not current behavior.

[Example code](../../../testdata/rules/shop/calendar.go) · [Example rules](../../../testdata/rules/shop/calendar_test.go) · [Short definitions](../../../internal/core/Dates.lean) · [Their proofs](../../../stdlib/time/dates.lean) · [Facts about the calendar](../../../cmd/vergo/rule_calendar.lean) · [Tests](../../../cmd/vergo/prove_time_test.go)

Billing, reports and schedulers work with dates. A rule that called `time.Date`, `Year` or `Weekday` was blocked, because these functions read the location of a time, which had no model.

## What works now

```go
// ShipDay returns the next day after t on which the shop is open.
func ShipDay(t time.Time) time.Time {
	t = t.UTC().AddDate(0, 0, 1)
	switch t.Weekday() {
	case time.Saturday:
		return t.AddDate(0, 0, 2)
	case time.Sunday:
		return t.AddDate(0, 0, 1)
	}
	return t
}

func RuleShipsOnOpenDay(t time.Time) bool { return !ruleEra(t) || !Weekend(ShipDay(t)) }
```

* **Dates.** `time.Date`, `AddDate`, `Date`, `Year`, `Month`, `Day`, `YearDay`, `Weekday`, `Clock`, `Hour`, `Minute`, `Second` and `Nanosecond` work for times in UTC.
* **Locations are values.** `time.UTC`, `time.Local`, a `*time.Location` in an input or a field, `In` and `Location` work.
* **`==` on two times** compares what Go compares, so `slices.Contains` works on a list of times.

This holds for rules on 64-bit targets.

`vergo try` tests a rule with several time zones when an input has a `*time.Location`. Before, it always left such a field nil.

## What the model says about time zones

A location is a pointer, and the model keeps only which one it is: nil, UTC, the local one or another. It knows the offset of UTC and of no other zone. A function that needs another offset panics in the model. No rule can be proved with such a call, so the model never claims a date in a zone that it does not know. If a rule about dates stays `unproved`, the message says to call `UTC()` first.

## Why the calendar is right

Go counts days from a year about 292 billion years ago and turns them into a date with multiplications that are hard to follow. Vergo replaces this by [shorter definitions](../../../internal/core/Dates.lean) with whole numbers. As for the other functions of package `time`, this is not an assumption:

* [A Lean proof](../../../stdlib/time/dates.lean) shows that each definition gives the same result as the model of Go's source, for every valid time and every argument, also when the numbers wrap around.
* `TestTimeSource` checks this proof against the source of Go 1.26 and Go 1.27.
* `vergo verify` checks that your Go has the same source.

The proofs of rules use [facts about these definitions](../../../cmd/vergo/rule_calendar.lean): a date that is made and read back stays the same if its day is at most 28, the day before the first of a month is the 28th to the 31st of the month before, and a day of the year is 1 to 366. Vergo compiles them once and not for each rule.

## Limits

* The date of a time in a zone other than UTC is not known, also for `time.Local`. [Milestone 133](milestone-133.md) adds these.
* `Format`, `time.Parse`, `time.LoadLocation`, `Round` and `Truncate` have no model.
* A rule that is false far in the future stays `unproved`. Go's calendar overflows about 292 billion years from now, so `t.AddDate(0, 0, 7)` can be a different weekday than `t`. Limit the year, as `ruleEra` in the example does.
* Dates that a loop computes step by step stay `unproved` in most rules.
* `time.Date` with a day from 29 to 31 is proved for a constant date, but not that a day in this range is kept, even if the month is long enough.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestTime
go test -count=1 ./cmd/vergo -run 'TestTimeSource|TestTimeRules|TestDateRules'
```

The hunt for wrong models compared 18 functions about dates with compiled Go through a rule, with 400 inputs each, among them dates at both ends of the calendar, empty lists and missing keys. It found no difference in UTC. For a function that reads the hour in the local zone, the model panics and Go does not, as described above.
