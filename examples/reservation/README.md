# A reservation pool

A fixed capacity sits in three buckets: free, held and used. `Reserve` moves
capacity from free to held. `Commit` moves it from held to used. `Release` and
`Cancel` put it back.

## The property

Across every finite sequence of those calls, the three buckets still sum to
the original capacity.

## The contract

[`Contract.lean`](Contract.lean) states that property. [`Proof.lean`](Proof.lean)
is the proof.

## Run

From the repository root:

```sh
go run ./cmd/vergo check -pkg ./examples/reservation \
  -machine State.Reserve,State.Commit,State.Release,State.Cancel \
  -contract examples/reservation/Contract.lean \
  -proof examples/reservation/Proof.lean
```

## Expected outcome

The check reports `model_proved`. The
[examples guide](../../docs/examples.md#what-contracts-can-say) describes the
same property.
