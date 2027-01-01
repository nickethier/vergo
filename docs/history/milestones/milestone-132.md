# Milestone 132 — Insert into a list and remove doubles
Historical, not current behavior.

[Example code](../../../testdata/rules/shop/lineup.go) · [Example rules](../../../testdata/rules/shop/lineup_test.go) · [Compared functions](../../../internal/core/testdata/inserts/inserts.go) · [Tests](../../../internal/core/inserts_test.go)

Code that keeps a list in order often searches a position with `slices.BinarySearch` and adds an element there with `slices.Insert`. `slices.Compact` removes doubles after a sort. A rule that called one of them was blocked.

## What works now

```go
// Add puts t where it belongs, unless it is there.
func (l *Lineup) Add(t time.Time) {
	i, found := slices.BinarySearchFunc(l.Times, t, time.Time.Compare)
	if !found {
		l.Times = slices.Insert(l.Times, i, t)
	}
}
```

`slices.Insert`, `slices.Compact` and `slices.CompactFunc` have a model for every type of element that Vergo supports, among them numbers, texts, structs and times. These rules are proved for every list, position and element:

* The new element is at its position.
* The elements before it stay where they were, and the others move by one.
* The list has one more element. This proof uses the [limit on the length of slices](milestone-131.md).
* `slices.CompactFunc` gives a list that is not longer.

The last proofs needed a new step in the prover. It finds the part of a joined list that a position belongs to, and compares positions instead of elements.

## What Vergo assumes

`slices.Insert` asks for the capacity of its list and then works in place or in new memory. `slices.Compact` writes to the list from which it reads. The model of a list has no capacity, so Vergo [uses other code](../../../internal/core/slice_sources.go) for the three functions, which gives the same result. It does this only if your Go has the code that it knows, and Go 1.26 and Go 1.27 have it.

Nothing proves that both do the same, so this is an assumption. Every report about a rule that uses one of these functions names it. Tests compare the results with real Go.

For strings, Booleans and integers, `slices.Compact` uses [the model of milestone 127](milestone-127.md), with the same assumption. The other types of elements use the shorter code.

What happens to the old list is not a part of this assumption. Go can overwrite its elements or not, so Vergo rejects code that reads the old list afterwards, or that changes one of the two lists while the other is in use:

```go
b := slices.Insert(a, 1, x)
return a[1] // x, or the old element
```

## Limits

* Rules that need a loop over the result mostly stay `unproved`. Examples are that a sorted list is still sorted after an insert, and that `slices.Compact` loses no element.
* `slices.Insert(a, i, a...)`, with elements of the same list, is rejected.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestInsert|TestSliceSources'
go build -o /tmp/vergo ./cmd/vergo
cd testdata/rules/shop && /tmp/vergo verify -run 'Lineup|Moved|OncePer' .
```

The hunt for wrong models compared 16 functions with compiled Go, directly and through a rule, on both architectures, with 1,500 inputs each. It found no difference. It also tried 12 functions that read or change the old list, and Vergo rejects all of them.
