# Compose three small functions

`Join` calls `Triple` and `Pair`. It returns the original third input, then the
sum and difference of a swapped pair.

## The property

For every `uint64` triple `(x, y, z)`, `Join` returns `(x, z+y, z-y)`.

## The contract

[`Join.lean`](Join.lean) states that property. [`JoinProof.lean`](JoinProof.lean)
is the proof.

## Run

From the repository root:

```sh
go run ./cmd/vergo check -profile auto -pkg ./examples/automatic -func Join \
  -contract examples/automatic/Join.lean -proof examples/automatic/JoinProof.lean
```

## Expected outcome

The check reports `model_proved`.
