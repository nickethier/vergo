# A quota that a policy can freeze

`State.Step` accepts a cost when the policy allows it and enough remains.
A rejected request leaves every field unchanged. A frozen quota accepts
nothing.

## The property

Rejection preserves the state. Acceptance deducts the cost and counts the
request.

## The contract

[`Step.lean`](Step.lean) is the contract. [`StepProof.lean`](StepProof.lean) is
the proof.

## Run

From the repository root:

```sh
go run ./cmd/vergo check -profile auto -pkg ./examples/records \
  -func State.Step -contract examples/records/Step.lean \
  -proof examples/records/StepProof.lean
```

## Expected outcome

The check reports `model_proved`.
