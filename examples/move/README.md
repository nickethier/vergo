# Transfer and composition

From the repository root, build the verifier and enter the nested Go module containing [Move](../../research/fixtures/cases.go) and [MoveTwice](../../research/fixtures/sequence.go).

```sh
go build -o ./vergo ./cmd/vergo
cd research/fixtures
../../vergo check -profile move -pkg . -func Move \
  -proof ../../examples/move/Move.lean
../../vergo check -profile sequence -pkg . -func MoveTwice \
  -proof ../../examples/move/MoveTwice.lean \
  -helper-proof ../../examples/move/Move.lean
```

The [single-step contract](../../internal/contracts/move.lean) requires exact acceptance when the source has enough funds and the destination can represent the result. Rejection preserves the original pool. Every result has two uint64 balances and preserves their mathematical sum, even when the total exceeds the maximum uint64.

The [sequence contract](../../internal/contracts/sequence.lean) specifies two unconditional Go calls, the exact ending pool and both flags in order. A separate theorem proves conservation for any finite list of valid requests folded in Lean over the extracted Go step. Only the two-call driver was extracted from Go.

[Regression tests](../../cmd/vergo/move_test.go) check both targets and prove counterexamples for three defective Go programs. Here M is 2⁶⁴ − 1.

| Defect | Initial pool | Requests | Expected | Observed |
|---|---|---|---|---|
| Always reject | (3, 4) | 2 | (1, 6), true | (3, 4), false |
| Drop destination guard | (1, M) | 1 | (1, M), false | (0, 0), true |
| Swap flags | (3, 4) | 5 then 2 | (1, 6), false, true | (1, 6), true, false |
