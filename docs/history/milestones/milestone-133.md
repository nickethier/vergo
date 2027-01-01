# Milestone 133 — Dates in other time zones
Historical, not current behavior.

[Example code](../../../testdata/rules/shop/opening.go) · [Example rules](../../../testdata/rules/shop/opening_test.go) · [Offsets](../../../internal/core/Zones.lean) · [Short definitions](../../../internal/core/Dates.lean) · [Their proofs](../../../stdlib/time/dates.lean) · [Tests](../../../cmd/vergo/prove_time_test.go)

[Milestone 129](milestone-129.md) made dates work in UTC. Most code also reads the hour or the date of a time as it is, in the zone of a shop or of the computer. A rule about such code stayed `unproved`, even if it holds in every time zone.

## What works now

```go
// Open reports whether the shop is open at t.
func (o Opening) Open(t time.Time) bool {
	hour := o.local(t).Hour() // on the clocks of the shop
	if o.From <= o.To {
		return hour >= o.From && hour < o.To
	}
	return hour >= o.From || hour < o.To
}

// RuleOpenOrClosed says that the shop is closed exactly while one with the opposite hours is open.
func RuleOpenOrClosed(o Opening, t time.Time) bool {
	night := Opening{Zone: o.Zone, From: o.To, To: o.From}
	return o.From == o.To || o.Open(t) != night.Open(t)
}
```

`Year`, `Month`, `Day`, `YearDay`, `Weekday`, `Date`, `Clock`, `Hour`, `Minute`, `Second`, `AddDate` and `time.Date` work in every time zone: UTC, `time.Local`, and a `*time.Location` in an input or a field. Vergo proves, for example, that

* two times that are the same moment have the same date and hour in the same zone,
* the start of a day, made with `time.Date` from the year, month and day of `t`, has the location of `t`,
* a time with the location `time.UTC` has the same hour as `t.UTC()`.

A rule that also needs a loop can use hours, minutes, seconds, weekdays, months and days of the month, because Vergo knows their ranges there. For example, it proves that a schedule which lists one hour runs only if that hour exists:

```go
func (s Schedule) Runs(t time.Time) bool {
	return slices.Contains(s.Minutes, t.Minute()) && slices.Contains(s.Hours, t.Hour())
}

func RuleHourExists(s Schedule, t time.Time) bool {
	return !s.Runs(t) || len(s.Hours) != 1 || s.Hours[0] >= 0 && s.Hours[0] < 24
}
```

## What a proof uses about a time zone

Go finds the offset of a zone in tables that it reads from a file. The model has no tables. It says that the offset is some number that depends on the zone and the moment, and that nobody knows this number. For UTC and for a time without a location the offset is zero, and this needs no assumption. `time.Date` starts from a date and not from a moment. What it subtracts at the end is also an unknown number, which depends on the zone and the date.

Reports name what this takes for granted, as the assumption `time_zones`:

> A time zone always gives the same answer for the same moment, and asking it does not panic. This matters only for times that are not in UTC. A proof uses nothing else about the offset of such a zone.

Go never changes a zone after it has loaded it. The report names the assumption for every rule whose code asks for an offset, also if the code has called `UTC()` before.

As before, the short definitions are proved against Go's source, which Vergo reads with two edits: in place of the two searches in a table stands a call of an unknown function. `TestTimeSource` checks the proofs for Go 1.26 and Go 1.27, and `vergo verify` checks that your Go has the same source.

## Limits

* No proof knows that an offset is less than a day, or that it changes only twice a year. So Vergo does not prove that `time.Date` gives back its hour, or that a day has 24 hours. Such rules are often false: when clocks go forward, an hour is missing, in some zones the one after midnight.
* The rest of the limits of [Milestone 129](milestone-129.md#limits) stay, such as no `time.LoadLocation`. In a rule with a loop, Vergo knows the ranges of the parts of a date, but not which date comes next.
* This holds for rules on 64-bit targets.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTime|TestZones'
go test -count=1 ./cmd/vergo -run 'TestTimeSource|TestDateRules|TestZoneRules|TestScheduleRules'
```

The hunt for wrong models compared 13 functions about hours, dates, locations and lists of times with compiled Go. The model's evaluator asks the zone of the computer, so the hunt ran with the computer's zone set to New York, Lord Howe, Kathmandu and Dublin, with 400 inputs per function. Clocks on Lord Howe change by half an hour, and Kathmandu is 5:45 ahead of UTC. With UTC, it also ran the models in Lean. It found no difference.
