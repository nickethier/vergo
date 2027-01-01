# Milestone 128 — Lists of times
Historical, not current behavior.

[Example code](../../../testdata/rules/shop/pickups.go) · [Example rules](../../../testdata/rules/shop/pickups_test.go) · [Short definitions](../../../internal/core/Times.lean) · [Their proofs](../../../stdlib/time/source.lean) · [Loop prover](../../../cmd/vergo/rule_loop.lean) · [Tests](../../../cmd/vergo/prove_time_test.go)

Schedulers, sessions and rate limiters keep lists of times. A rule could use such a list only if a single function took it as an argument. A rule that called a second function with the list, or a struct with the list in a field, was blocked.

## What works now

```go
type Counter struct {
	Name    string
	Pickups []time.Time
	Limit   int
}

func (c *Counter) Clear(now time.Time) {
	var left []time.Time
	for _, at := range c.Pickups {
		if at.After(now) {
			left = append(left, at)
		}
	}
	c.Pickups = left
}

func RulePickupsLeftAreLater(c Counter, now time.Time, i int) bool {
	c.Clear(now)
	return i < 0 || i >= len(c.Pickups) || c.Pickups[i].After(now)
}
```

* **A list of times is a list like others.** It can be an argument, a result, or a field that a method reads and replaces, and functions can pass it on.
* **A method can be named by its type.** `slices.IsSortedFunc(runs, time.Time.Compare)` and `slices.BinarySearchFunc(events, e, Event.Compare)` pass a function whose first parameter is the receiver. This works for the methods of all named types, not only for times.

## What the proofs know about the order of times

The proof step for loops knew nothing about times, so it opened their definitions and ran out of steps. Now it leaves `Compare` closed and uses two facts about it:

* `t.Compare(u)` is -1, 0 or 1.
* `u.Compare(t)` is the opposite of `t.Compare(u)`.

`Before`, `After` and `Equal` are defined through `Compare`. These facts hold for every time, also for one that is not well formed, and so do the definitions. [The Lean proof](../../../stdlib/time/source.lean) about Go's source, which `TestTimeSource` checks, covers this too. There is no new assumption.

The proofs do not use that the order is transitive, because it is not. `Before` compares monotonic readings when both times have one, and wall clocks otherwise. If the system clock was changed, `a.Before(b) && b.Before(c)` can hold when `a.Before(c)` does not. So Vergo leaves these two rules `unproved`, and rightly so:

```go
func RuleSortedEverywhere(runs []time.Time, i, j int) bool {
	return !InOrder(runs) || i < 0 || j <= i || j >= len(runs) || !runs[j].Before(runs[i])
}

func RuleNewest(runs []time.Time, i int) bool {
	return i < 0 || i >= len(runs) || !runs[i].After(Newest(runs))
}
```

`vergo try` finds no failing input for them, since it does not make times whose two clocks disagree.

## Neighbours in a list

A loop that checks whether a list is in order compares each element with the one before it. Rules about the result stayed `unproved`, for numbers as well as for times:

```go
func RulePricesRise(prices []int, i int) bool {
	return !PricesRise(prices) || i < 1 || i >= len(prices) || prices[i-1] <= prices[i]
}
```

The prover now remembers such a comparison for each pair that the loop has passed. The loop can go up or down, and can be the one in `slices.IsSorted` or `slices.IsSortedFunc`.

## Limits

* `==` on two times and `slices.Contains` on a list of times compare the locations. Only [rules on 64-bit targets](milestone-129.md) have a model of these.
* [Milestone 132](milestone-132.md) adds `slices.Insert` and `slices.Compact`.
* A map whose values are lists of times has no model.
* A method expression can be passed to a function, but not called directly, as in `time.Time.Before(a, b)`.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestFunctionValues|TestTime'
go test -count=1 ./cmd/vergo -run 'TestTimeSource|TestTimeRules|TestLoopRules'
```

The hunt for wrong models compared 20 functions about lists of times with compiled Go, directly and through a rule, on both architectures, and found no difference.
