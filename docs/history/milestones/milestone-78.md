# Milestone 78 — Loops over a map argument
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m78_map_range/probes.go) · [Rejected functions](../../../testdata/conformance/m78_map_range/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m78_map_range/verify/) · [Conformance suite](../../../testdata/conformance/m78_map_range/suite.yaml) · [Lowering](../../../internal/core/map_range.go) · [Differential test](../../../internal/core/map_range_test.go)

"No item in stock has a negative count" is a loop over a map. [Milestone 66](milestone-66.md) let functions look up keys in a map from their caller, but not loop over it. Now `for k, v := range m` works in functions and in [Go rules](../../rules.md), and Vergo proves rules that connect such a loop with a lookup.

## What the proofs establish

* **Empty** returns from its first visit, and is true exactly for a map without entries.
* **AllPositive** is not true if a lookup of any key finds an element that is not positive.
* **Set.Names** returns every key once, in the order of the list that models the map.

The contracts cover linux/386 and linux/amd64.

## Any order

Go can pick a new order for every loop. In the model a map is a list of pairs, and a loop visits the distinct keys in the order of that list. Every order of the same map has its own list, so a proof about all lists covers all orders.

This is only right if a run loops over each map at most once. With two loops, Go can use two orders and the list has just one. The loader therefore rejects a function if, after a loop over a map, a run can get to another one over the same map. A call counts as a loop over the maps that the callee loops over, so `First(m) == First(m)` is rejected as well. Two loops in different branches are fine, and so is one loop over each of two maps.

A map that the function makes is different. Its list is in the order of the writes, which is one order of many, so a loop over it is rejected. [Milestone 43](milestone-43.md) covers small local maps with fixed keys.

The report states this as an assumption. A contract that uses the model twice with the same list does not cover two calls in Go.

## The model

The IR has one new operation. `map-key` gives the key at a position among the distinct keys. The loop keeps the position, which grows by one on each pass, and finds the element with the lookup from Milestone 66. The validator accepts `map-key` only for an input that the loader has listed in `map_visits`.

## Proofs of Go rules

Take `!ValidStock(stock) || stock[item] >= 0`. The loop knows positions and the rule knows a key. For each key that a rule looks up, the prover now takes two cases. Either the map does not have the key, or the key has a position that the loop gets to. In the second case the facts about earlier positions settle the rule.

The [test](../../../cmd/vergo/prove_test.go) proves six rules, about a largest element, a check of all elements, a search, a subset and a count. It finds two false ones. Rules about a sum over all elements are not proved automatically.

## Remaining rejections

| Probe | Why |
|---|---|
| TwoCalls, TwoLoops, LoopThenCall, Repeated, Nested, TwoArguments | A run can loop over the same map twice |
| Local, LocalFirst | A map that the function makes |
| Chosen | A variable that is one of two maps |
| Drop | A write to the map |
| Settings.Total | A map in a struct field, which [Milestone 79](milestone-79.md) lets the code read but not loop over |

A parameter of type `map[bool]uint64` keeps its [older model](milestone-18.md) and has no loops.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains two rules, about stock and orders by hour. Vergo proves both. On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 3 of 5,476. Library code that loops over a map mostly sorts the keys or fills another map, which needs more than the loop.

## Checks

The oracle compares 142 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Where a result shows the order, the test passes the entries to the model in the order that Go used. A separate test runs the rejected functions and sees Go change the order. Forged IR that visits an unlisted input fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestMapRange'
go test -count=1 ./cmd/vergo -run 'TestConformance/m78|TestVerifyMapRangeRules'
```
