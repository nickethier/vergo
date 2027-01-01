# Milestone 114 — Prove Go's stable sort and what math.Floor returns
Historical, not current behavior.

[The proofs](../../../stdlib/README.md) · [Targets](../../../stdlib/vergo.yaml) · [Lemmas about stable sorting](../../../internal/contracts/StableSort.lean) · [Lemmas about rounding](../../../internal/contracts/FloatStep.lean) · [Mutation test](../../../cmd/vergo/sort_func_test.go)

This continues [milestone 113](milestone-113.md): fewer of Vergo's assumptions about Go's library rest on trust alone. All proofs hold for Go 1.26 and Go 1.27, run every night, and are required for a release.

## What is proved

| Function | What the proof says |
|---|---|
| `slices.SortStableFunc` | It always ends, keeps the elements, puts them in the order of the comparison, and keeps the order of elements that compare as equal |
| `strconv.Quote` | It always returns, without a panic, a text that starts and ends with a double quote, if the length of its input times three fits an `int` |
| `math.Floor`, `Ceil`, `Trunc` | Go's own code returns exactly what Vergo's definitions say |

## Stable sorting

`slices.SortStableFunc` sorts blocks of 20 elements, then merges neighboring blocks in place. The merge finds a cut by binary search, swaps the two middle parts by rotation, and calls itself on both halves. The proof covers each of these steps. As for [`slices.SortFunc`](../../../stdlib/README.md#sorting-other-types), it uses numbers of which the comparison sees only the upper half.

Stable means that for each key, the list of elements with that key is the same before and after.

A mutation test makes small changes to Go's code, such as `<=` in place of `<` in one comparison, and checks that the proof then fails.

## Rounding

[Milestone 112](milestone-112.md) proved that Go's code for `math.Floor`, `Ceil` and `Trunc` returns the right whole number. Rules in Go use other definitions, from [milestone 108](milestone-108.md#rounding), which compute the bits of the result. The proofs now connect the two. A mistake in one of these definitions would break a proof.

## What Vergo can translate now

- **Several loops that write a slice.** A function with three loops, or with five to eight, had no model if it wrote its slice. The older layouts for one, two and four loops are unchanged, and so are their proofs.
- **Code that reserves memory.** `strconv.Quote` moves its buffer to larger memory before it appends. Vergo recognizes this statement in one exact form and treats it as an append of nothing, which leaves the elements alone and may move them. It rejects a program that could tell the difference.

## What reports say

Where a proof depends on Go's sorting, searching or rounding, the assumption in the report now also says which part has a proof of its own, and which part does not.

## What is still assumed

- Assembly gives the same answers as Go's own code for the same function. Tests compare them.
- `sort.Slice`, `sort.SliceStable` and the rest of package `sort`. `sort.Slice` swaps elements through package `reflect`, which Vergo does not translate.
- The `Error` method of `strconv.NumError` returns. Its largest part, `strconv.Quote`, is now proved, but the method also asks the error inside it for its text.
