# Milestone 85 — Loops that find a struct
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m85_find/probes.go) · [Contracts and proofs](../../../testdata/conformance/m85_find/verify/) · [Conformance suite](../../../testdata/conformance/m85_find/suite.yaml) · [Differential test](../../../internal/core/kept_values_test.go)

Many Go functions look through a list and return one of its structs, or a pointer to it: the user with an ID, the cheapest item, the latest entry. Vergo now models functions and [Go rules](../../rules.md) with such loops.

```go
func Cheapest(items []Item) *Item {
	var best *Item
	for i := range items {
		if best == nil || items[i].Price < best.Price {
			best = &items[i]
		}
	}
	return best
}
```

## What the proofs establish

* **Find** returns the pointer to the first item with an ID, or nil if there is none.
* **Shelf.Get** does the same for a list in a struct, and returns an error exactly when it finds nothing.
* **Element** returns a pointer to the first element that matches.
* **Latest** points to an element that no other element comes after. It returns nil only for an empty list.
* **Smallest** returns one of the pointers in a list, and no number in the list is below it.

The contracts cover linux/386 and linux/amd64. They hold for lists shorter than 2³¹. Find and Shelf.Get read each item, so their contracts ask for a list without nil pointers.

## The model

A loop can now keep a struct, or a pointer as in [Milestone 73](milestone-73.md), from one pass to the next, and return it. In Lean it is one more argument of `run`:

```lean
def run (tags : List GoRecords.Tag) : Nat → GoRecords.TagPointer → Int → Int → Step
```

A struct can also have a field with a slice of pointers, such as `users []*User`.

## Why this is sound

A kept pointer holds what it points to at that moment. This is right only if nothing changes that memory later.

* **A loop variable.** Since Go 1.22, each pass of a loop has a new variable, so `best = &item` points to one that no later pass changes. Vergo reads this from the compiled form of the loop, where each pass allocates the variable. In a module with an older `go` line, all passes share one variable, and Vergo rejects the function.
* **An element of a slice.** Vergo rejects a function that keeps the address of an element if it, or anything that it calls, appends to a list of the same type or stores an element in one. Lists can share memory, so an append after `tags[:0]` would change the element.

## Model boundary

| Probe | Use |
|---|---|
| Reused | A variable that all passes share |
| Emptied | A write to an element after its address was kept |
| Overwritten | An append that can change an element with a pointer |
| Raise | A write to the struct that the loop found |

## Effect on the benchmarks

The [32-module benchmark](../../module-coverage.md) rises from 858 to 865 accepted functions of 5,476, and Lean accepts the models of all seven.

The [rules benchmark](../../rule-coverage.md) gains three rules about such loops. Vergo proves that a found user has the ID. It models the other two, about the cheapest item and about an error for a missing user, and finds no input that breaks them, but does not prove them yet. That makes 71 of 79.

## Checks

The oracle compares 278 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Five Go functions outside the model are rejected. Reused, Emptied and Overwritten also run natively, to show that the later write changes the result. Forged IR that follows a kept pointer without a test for nil fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestKeptValue'
go test -count=1 ./cmd/vergo -run 'TestConformance/m85'
```
