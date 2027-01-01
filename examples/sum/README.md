# Sum of bytes below n

`Sum8` adds the bytes `0` through `n-1` and returns the sum as a `uint8`.

## The property

The result equals the mathematical prefix sum, modulo 256.

## The contract

[`Sum8.lean`](Sum8.lean) states that property. [`Sum8Proof.lean`](Sum8Proof.lean)
is the proof.

## Run

From the repository root:

```sh
go run ./cmd/vergo check -pkg ./examples/sum -func Sum8 \
  -profile byte-loop -contract examples/sum/Sum8.lean \
  -proof examples/sum/Sum8Proof.lean
```

## Expected outcome

The check reports `model_proved`. [Phase 2](../../docs/history/phases/phase-2.md) records this
as the first loop proof.
