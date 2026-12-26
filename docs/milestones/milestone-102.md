# Milestone 102 — Times

[Go functions](../../testdata/conformance/m102_times/probes.go) · [Rejected functions](../../testdata/conformance/m102_times/rejected.go) · [Contracts and proofs](../../testdata/conformance/m102_times/verify/) · [Conformance suite](../../testdata/conformance/m102_times/suite.yaml) · [Skipped fields](../../internal/core/skipped_fields.go) · [Ignored values](../../internal/core/ignored_values.go) · [Differential test](../../internal/core/times_test.go)

Many functions take a time, compare it with another and return or store a new one:

```go
func (t Token) Deadline() time.Time { return t.Issued.Add(t.TTL) }

func (q *Query) Renew() { q.Token.Issued = q.Now }
```

A `time.Time` holds a pointer to its location, which has no model. Vergo already accepted a struct with [such a field](milestone-46.md) as an input, but not as a result, a loop variable or something to store. It now accepts all three. The code can also choose a location, as in `t.UTC()` and `time.Unix(s, 0)`, as long as nothing reads it.

## What the proofs establish

* **Renew** sets the time of the token to the time of the request and leaves the rest alone.
* **UTC** drops the monotonic clock reading. A time without one stays as it is.
* **Mean** adds to a sum in its receiver and divides by a count. It panics for a count of zero, and otherwise keeps the new sum.
* **Chained** gives pointers to a method that only stores them in a field without a model. The numbers in the result do not depend on them.

The contracts cover linux/386 and linux/amd64.

<!-- TODO(times): state what the rules about Before, Sub and Add prove, and the short Lean definitions that replace the library code. -->

## The model

The Lean structure of a time has the two fields `wall` and `ext`, and leaves out the location. These hold the seconds, the nanoseconds and the monotonic clock reading, so the model follows the Go code of `After`, `Sub` or `Add` instead of assuming what they do.

The report lists the location:

```text
time.Time has fields that are not modeled: loc (*time.Location). The code never reads them. It can set them, or copy them with the struct that holds them, but nothing else in the result depends on them. The proof says nothing about their contents.
```

`UTC` calls `t.setLoc(&utcLoc)`, and `setLoc` compares the pointer before it stores it. Vergo leaves such a pointer out of the model. The pointer can be the last parameter of a called function, a package variable, or a variable that a branch sets. Each use must be a store to a skipped field, a call that treats it the same way, or a comparison whose branches change nothing except such pointers.

A pointer method that writes to its receiver can now divide, and shift by a signed number. A division by zero is a panic in the model, like an index out of range. Before, Vergo rejected such a method, which ruled out most rate limiters:

```go
n := int(l.Now.Sub(l.Last) / l.Every)
```

## Why this is sound

* Take two inputs that differ only in fields without a model. No instruction that Vergo accepts can tell them apart, so both runs take the same branches and compute the same modeled fields.
* A copy, a result or a store of the whole struct moves the skipped fields along with it. It does not let them reach a modeled value.
* An ignored pointer is never followed. If a branch depends on one, both sides lead to the same place and neither does anything that the model would show.
* A comparison of whole structs, a conversion to another type and any read of a skipped field stay rejected, also in serialized models that the validator checks.
* The proof does not say what a skipped field holds in a result. The report says so for every function that returns such a struct.

## Trying rules with times

`vergo try` skipped every rule with a time, because the fields of `time.Time` are not exported. It now makes dates, the zero time, times centuries away, and times with a monotonic clock reading. Two times in one input are often equal or a few nanoseconds apart, since that is where comparisons go wrong. A failure is printed as Go code:

```text
RulePassAgeNotNegative(p=Pass{Issued: time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC)}, now=time.Time{})
```

Go code cannot write down a monotonic reading. Such a time is always `time.Now()` plus some duration, and a saved test calls `time.Now` once for all of them. Vergo does not try times whose wall clock and monotonic clock disagree, as after a change of the system clock.

## Model boundary

| Probe | Use |
|---|---|
| Identical | `==` on two times, which also compares their locations |
| Year | A calendar date, which depends on the location |
| In, IsUTC | `time.UTC` as a value, and reading the location |
| Now | `time.Now` |
| Rounded | `Round`, which divides 128-bit numbers in a loop |
| Job.Follow | Reading a field without a model |
| Job.link, Linked | A pointer that is stored in such a field, but also read |

A loop over structs that calls a method on a time in each of them is rejected too.

## Effect on the benchmarks

The [rules benchmark](../rule-coverage.md) gains eleven rules about passes, reminders and a rate limiter, each of which uses times. Two are false on purpose, and `vergo try` finds an input that breaks each. One counts valid passes in a loop and is blocked.

<!-- TODO(times): state how many of the others are proved. -->

## Checks

The oracle compares the compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on both architectures. Its times have the zero value, times billions of years away, neighbouring nanoseconds, and monotonic readings on one or both sides. Eight Go functions outside the model are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTime|TestSkipped'
go test -count=1 ./internal/try
go test -count=1 ./cmd/vergo -run 'TestConformance/m102'
```
