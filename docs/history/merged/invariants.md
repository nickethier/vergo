# Proving an invariant over arbitrary finite traces
Historical, not current behavior.

A Go transition can have acyclic control flow even when callers execute it millions of times. Import `Trace` in the Lean contract to reason about repeated calls. Vergo embeds [Trace.lean](../../../internal/contracts/Trace.lean), hashes it with the other proof inputs and includes it in standalone exports. The generated Go model stays unchanged.

## Check the quota example

```sh
go build -o vergo ./cmd/vergo
./vergo obligations -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean
./vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

The [contract](../../../examples/records/Step.lean) requires both the exact one-call behavior and a theorem for every initial state and list of requests. Each request carries its own policy and cost. The [proof](../../../examples/records/StepProof.lean) uses the one-call theorem to prove that a Go state and a reference ledger stay in agreement.

The ledger starts with zero spending and zero accepted requests. It decides eligibility using the initial quota and cumulative spending in unbounded natural numbers. It never looks at the Go implementation's intermediate states. After any finite sequence, including any prefix,

- Remaining quota plus cumulative accepted cost equals the starting quota in natural numbers. This rules out underflow and overspending.
- The counter equals its starting value plus the ledger's accepted count modulo the Go word size. Accepting a zero-cost request at the maximum counter value legitimately wraps it to zero.
- The frozen flag equals its starting value.

For example, start with five units and the largest possible counter. An enabled request for five at a limit of five spends the balance and wraps the counter. A request for one fails, then an enabled zero-cost request succeeds. The final balance is zero and the counter is one.

## Reuse the induction lemmas

Import `Model` and `Trace` at the top of the contract. Define a transition of type `S → E → S` that applies `implementation`. Bundle multiple Go arguments into an event, as in the quota example. `Vergo.Trace.run step s events` folds left in list order. The empty list returns the supplied state. `run_append` splits execution at any checkpoint.

For a single-state invariant, a contract can quantify over valid starting states and events. Given a predicate `Valid` and a transition `step`, the proof has this shape.

```lean
-- Contract module
def Contract : Prop :=
  ∀ s, Valid s → ∀ events, Valid (Vergo.Trace.run step s events)

-- Proof module, after proving preserve : ∀ s e, Valid s → Valid (step s e)
theorem proved : Contract := by
  intro s initial events
  exact Vergo.Trace.invariant (I := Valid) initial preserve events
```

For an independent reference model, use `Vergo.Trace.related`. Prove the initial relation, then prove one event preserves the relation for any pair of related states. The two states can have different types. In the quota example this lets Lean keep exact totals beyond Go's machine range.

The theorem concerns finite sequential calls to the extracted model. A Go driver must actually thread the returned state into the next call for the result to apply. Concurrency, the caller's loop implementation and eventual progress require separate arguments.
