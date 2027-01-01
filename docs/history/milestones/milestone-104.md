# Milestone 104 — Sorting
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m104_sorting/probes.go) · [Rejected functions](../../../testdata/conformance/m104_sorting/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m104_sorting/verify/) · [Conformance suite](../../../testdata/conformance/m104_sorting/suite.yaml) · [Extraction](../../../internal/core/sorts.go) · [Sorted lists in Lean](../../../internal/core/Sort.lean) · [Tests on real Go](../../../testdata/conformance/m104_sorting/native_test.go)

Ordinary Go code sorts with the standard library and a short comparison:

```go
func BestReviews(reviews []Review, n int) []Review {
	out := slices.Clone(reviews)
	sort.Slice(out, func(i, j int) bool { return out[i].Stars > out[j].Stars })
	if n >= 0 && len(out) > n {
		out = out[:n]
	}
	return out
}
```

Vergo had no model of such a function. It now has one for `slices.Sort`, `slices.SortFunc`, `slices.SortStableFunc`, `sort.Slice`, `sort.SliceStable`, `sort.Ints` and `sort.Strings`.

## What the proofs establish

* **SortInts** returns the same numbers, and none is before a smaller one.
* **Ranking** uses `sort.Slice`. It returns the same rows, and none is before one with more points. Nothing is said about ties.
* **Settled** uses `slices.SortStableFunc`. Rows with the same points also keep their order.
* **Table.Sort** sorts a field of its receiver by points and then by place.

The contracts cover linux/386 and linux/amd64.

## The new assumption

Go's sort functions choose between several algorithms and call themselves. Vergo does not translate them. It assumes what their documentation says:

* The result has the same elements, each as often as before.
* If the comparison is a consistent order, the elements are in that order.
* `slices.SortStableFunc` and `sort.SliceStable` keep the order of elements that compare as equal. For `slices.SortFunc` and `sort.Slice`, the model says nothing about these elements, so a rule about them stays `unproved`.

If the comparison is not a consistent order, only the first point holds. An example is `a.Age - b.Age` when the difference can wrap around. The proof has to show that the comparison is an order. Vergo does this by itself for the usual comparisons.

Each report about code that sorts states the assumption. For lists of `uint64`, a [proof of Go's own code](../../examples.md) shows that `slices.Sort` in Go 1.26.12 sorts.

## The model

The copy of a function that [Milestone 94](milestone-94.md) and [Milestone 101](milestone-101.md) use now also replaces the call of a sort function. `sort.Slice(out, less)` becomes the assignment `out = sorted(out, less)`. A comparison of `out[i]` and `out[j]` becomes a function of two elements.

In Lean, `slices.Sort` is an insertion sort, because numbers and texts can be sorted in one way only. The sorts with a comparison are opaque: a proof can use the three points above and nothing else. The two sorts that can move ties are different functions in Lean, because they can put ties in different places.

## Why this is sound

* The assignment writes to the elements of the slice. So the existing checks reject code that reads them later under another name, and code that sorts a slice of its caller.
* The comparison of `sort.Slice` can use its indexes only to read the two elements of the slice that it sorts. `keys[i]` for another slice is rejected, because the elements of `keys` do not move.
* While Go sorts, the slice is half sorted. A comparison that also uses another slice of the same type could see that, so it is rejected.
* A comparison that has a loop, can panic, or writes something is rejected.
* Slices of floating-point numbers are rejected, because NaN has no place in the order.

## Model boundary

| Probe | Use |
|---|---|
| Caller | Sorting a slice that the caller can see |
| Shared | Reading the elements under another name after the sort |
| Part | Sorting a part of a slice, as in `slices.Sort(ys[1:])` |
| Other, Changing, Shares | Comparisons that read another slice by index, write, or divide |
| Floats | Floating-point numbers |
| ByCompare | `strings.Compare`, which Go writes in assembly. `cmp.Compare` works. |
| Reversed | `sort.Sort` and `sort.Reverse`, which sort through an interface |

## Rules in Go

`vergo verify` proves rules such as "the result is sorted", "it has the same elements", "the first review has the most stars" and "sorting twice changes nothing". The comparison in the rule can be an index, a loop, `slices.IsSorted` or `slices.IsSortedFunc`. The [rules benchmark](../../rule-coverage.md) gains fifteen rules about prices and reviews. Fourteen are proved. `vergo try` breaks the last one, which claims an order for ties.

A rule about the middle element stays `unproved` if it follows only from a loop over the original list, such as "the median of positive numbers is positive".

## Checks

Tests on compiled Go check the assumption for each sort function with 7,461 lists: all lists of up to six elements with four different keys, and 2,000 random lists with up to 299 elements. They count the elements, compare neighbors, check ties for the stable sorts, and sort each list twice. They also use a comparison that is no order.

The oracle compares eight compiled functions with fresh and JSON-restored evaluation, and with the executable and interpreted Lean models, on ten texts per architecture. The longest has 59 bytes. Proofs cannot compute what an opaque function returns, so Lean runs these models instead of proving each result. Functions that can move ties return only what the order decides. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSorts|TestSortUses|TestSortBoundary'
go test -count=1 ./cmd/vergo -run 'TestConformance/m104|TestSortingRules'
```
