# Milestone 95 — Write elements of a slice that a struct holds
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m95_held/probes.go) · [Rejected functions](../../../testdata/conformance/m95_held/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m95_held/verify/) · [Conformance suite](../../../testdata/conformance/m95_held/suite.yaml) · [Lowering](../../../internal/core/held_slices.go) · [Differential test](../../../internal/core/held_test.go) · [Rules](../../../cmd/vergo/prove_store_test.go)

A bit set, a histogram or a shopping cart keeps a slice in a struct and changes its elements in place:

```go
func NewSet(n int) *Set     { return &Set{words: make([]uint64, n)} }
func (s *Set) Add(i uint64) { s.words[i>>6] |= 1 << (i & 63) }

func (c *Cart) SetQty(i, qty int) { c.Items[i].Qty = max(qty, 0) }
```

These methods now have a model, and so does code that builds such a struct and calls them. The same holds for a named slice with a pointer receiver, as in `(*s)[i] = x`. A function can also change its own copy of a slice, made with `append([]int(nil), xs...)`.

## What the proofs establish

* **Set.Add** changes one bit of one word. The other words stay, and a number outside the set panics.
* **Cart.SetQty** changes the quantity of one item and nothing else.
* **Cart.Clear** sets every quantity to zero in a loop and keeps the names.

The contracts cover linux/386 and linux/amd64.

## Why a list is still enough

The model of a slice is the list of its elements. A write gives the field a new list. That is right only if nothing reads the same memory under another name later.

**In the method.** `s.words` always means what the field holds now. Code can keep the slice in a variable, as in `w := s.words; w[0] = v`, or the address of an element, as in `p := &c.Items[i]`. Both follow the field until it gets another slice. A read or a write through them after that is rejected.

**Between slices.** `checkOwnedSlices` treats such a write like an append that overwrites elements. After it, another slice that may share the memory cannot be read. This covers a copy of the struct, a part of the slice, the slice that the struct was made from, and a slice that a method returned.

**In the caller.** The method lists the field that it changes. Every caller that Vergo models gets the same check, so a rule or a constructor cannot hide a second name for the memory. When you verify the method alone, the report says what its other callers have to respect:

> Set.Add may change elements of arg0.words in place. No other slice may use its memory.

Go also panics in the middle of a method after some of its writes. As before, the model does not describe the fields after a panic.

## Rules

`vergo verify` proves rules such as these by itself:

```go
func RuleSeatFreed(s Seats, a, b uint64) bool {
	if a>>6 >= uint64(len(s.words)) {
		return true
	}
	taken := s.Taken(b)
	s.Free(a)
	return s.Taken(b) == (taken && a != b)
}

func RuleStockFits(s Stock, most int) bool {
	s.Limit(most) // A loop that lowers each count.
	for _, l := range s.Lines {
		if l.Count > most {
			return false
		}
	}
	return true
}
```

**Single bits.** The proofs look up what a store left at an index. For words, they then state what the rule says about one bit.

**Loops that store.** A loop that goes up by one and stores at its index has given each element that it passed a new value, and left the others alone. The prover states this for the list that the loop returns or keeps, and checks it one pass at a time. This also proves rules about functions that fill a new slice, as in `out[i] = x * 2`.

No proof uses a new assumption.

## Remaining rejections

| Probe | Use |
|---|---|
| Shared, Through | A read through a copy of the struct after a write |
| Snapshot, Address | A read through the slice that the struct was made from |
| Tail | A read through a part of the slice |
| Returned, Twice | A read through a slice that a method returned, or got as an argument |
| Caller, Value | A write to a slice of the caller through a struct that the function made or got by value |
| Boxed, Bound | A read through an interface that got the slice before the write, or through a function that got it before the field was replaced |
| Replaced, Grown | A write through the address of an element after the field got another slice |

A slice of the caller that is not in a struct can have its elements written only when they are numbers. A struct that has an array of the same element type cannot have the elements of its slice written, because the slice could be part of that array.

Rules about a loop that goes down, or that moves elements to other places, stay unproved.

## Effect on the benchmarks

In the [module benchmark](../../module-coverage.md), scan accepts 1,010 of 5,476 functions instead of 1,007. The three new ones are methods of a bit set. In the [rules benchmark](../../rule-coverage.md), all six new rules about changing elements are proved. Two rules about loops that were unproved before are proved now too, one of them about a slice that `append` builds. Vergo settles 126 of 135 rules, and proves 119.

## Checks

The oracle compares 19 compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. They call methods that swap, fill, add up and reverse elements, keep addresses, and replace the slice. Thirteen functions that read the memory under another name are rejected. Each target has a source challenge that the frozen contract rejects. Eleven true rules are proved automatically and four false ones are not.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestHeldSlice
go test -count=1 ./cmd/vergo -run 'TestConformance/m95|TestStoredElementRules|TestStoringLoopRules'
```
