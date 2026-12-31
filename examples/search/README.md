# Lower bound on a sorted slice

`LowerBound` returns the first index whose value is at least `key`, or
`len(xs)`. The input must be sorted. `LowerBoundHelper` does the same with
`Midpoint`.

## The property

For sorted `uint64` inputs, search returns the earliest insertion point.

## The contract

The lower-bound profile supplies the contract. The proofs are
[`LowerBound.proof`](LowerBound.proof), [`Midpoint.proof`](Midpoint.proof) and
[`LowerBoundHelper.proof`](LowerBoundHelper.proof).

## Run

From the repository root:

```sh
go run ./cmd/vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBound -proof examples/search/LowerBound.proof
```

## Expected outcome

The check reports `model_proved`. The
[examples guide](../../docs/examples.md#verify-binary-search-and-its-helper)
also checks the helper.
