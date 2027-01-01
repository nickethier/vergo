# Multi-transition verification
Historical, not current behavior.

## Feature plan and acceptance criteria

1. **Extraction.** Select methods from one SSA package snapshot. Require a common named value receiver, consistent field schemas and the same state type on return. Reject duplicate or incompatible methods.
2. **Events and observations.** Generate a typed Lean event per method, preserving each payload signature. Carry a returned Boolean as an observation. A state-only return has no observation.
3. **Agreement.** Compare dispatch through executable methods with dispatch through their quoted IR. Include all selected methods in the audit.
4. **Proof workflow.** Generate a preservation lemma with one premise per method. Export the machine, per-method IR hashes and source-linked obligations for proof authors.
5. **Lifecycle proof.** Prove capacity conservation and bounds across arbitrary sequences of Reserve, Commit, Release and Cancel, with a concrete initial state and explicit rejection behavior.
6. **Regression gates.** Compare Go, IR and Lean on mixed histories. Replay on both word sizes. Check malformed selections, standalone export, payload order and a mutation that violates conservation.

## Run the reservation proof

The [Go example](../../../examples/reservation/state.go) divides a fixed amount of capacity into free, held and used units. Run these commands at the repository root.

```sh
go build -o vergo ./cmd/vergo
methods=State.Reserve,State.Commit,State.Release,State.Cancel
pkg=./examples/reservation
./vergo validate -pkg "$pkg" -machine "$methods"
./vergo obligations -pkg "$pkg" -machine "$methods" -contract "$pkg/Contract.lean"
./vergo check -pkg "$pkg" -machine "$methods" \
  -contract "$pkg/Contract.lean" -proof "$pkg/Proof.lean"
```

Set `GOARCH=386` or `GOARCH=amd64` on the Vergo invocation to select a word width. Build the CLI for the host first. Replace `check` with `emit` to export the entire Lean project as one file. Use `extract` with just the package and machine to inspect the ordered array of IR roots.

| Method | Successful effect | Rejection |
| --- | --- | --- |
| Reserve(n) | Move n free units to held | n exceeds free |
| Commit(n) | Move n held units to used | n exceeds held |
| Release(n) | Move n used units to free | n exceeds used |
| Cancel() | Return all held units to free | Always succeeds, no flag |

The [contract](../../../examples/reservation/Contract.lean) states exact effects in natural numbers. Each rejected request must return the entire input state unchanged and report false. Zero-sized moves succeed. After **every finite history**, capacity is unchanged and the sum of the three bucket sizes equals it without modular wraparound. Each bucket is therefore bounded by capacity.

The [proof](../../../examples/reservation/Proof.lean) starts from any valid state. It separately covers an initially empty allocation where all capacity is free. The invariant supplies the upper bounds needed to prove that successful additions fit in a Go word. Checking the sum alone could miss a method that moves units to the wrong bucket. The separate effect theorem checks the direction, amount and return flag for every event at its actual position in the trace.

## Write a machine contract

1. Transitions must be total. Use a single-function contract for a method that can panic. Use `-machine Type.Method,Type.Other` instead of `-func`. This selects the auto profile. Declare each method once, in the order you want the proof premises. Each receives the same supported struct by value and returns that type or a pair of that type and bool. Arguments may differ across methods.
2. Import `Model` and `Trace` in the contract. Open `Machine` for the shared `State` type and the target-width `Word`. Define an invariant on the state. Give it an explicit fixed parameter for any initial quantity that must stay constant.
3. Use `Machine.Event` constructors such as `.on_Reserve n`. The fields follow Go parameter order after the receiver. `Machine.dispatch s e` returns the new state paired with `some true`, `some false` or `none` for a method without a flag. `Machine.step` projects the state. A Boolean return has no built-in success semantics. The contract assigns its meaning.
4. Apply `Machine.preserve` to get one goal per selected method, including each rejection path. The method models live under namespaces such as `Machine.T_Reserve`. Use `Vergo.Trace.invariant` for the final state and `Vergo.Trace.allSteps` for properties of every event. The [trace guide](invariants.md) covers the induction pattern.
5. Inspect `obligations` for the generated Lean modules, a preservation site per method and the qualified source sites. These are proof guidance. The audited proposition comes from the supplied contract. Review it for missing properties before accepting a proof.

## Evidence and limits

The package is loaded once per invocation. All methods share the same target, Go type identities and Lean structure declarations. The ordered list determines the combined IR hash. Per-method hashes include transitive callees and allow a reviewer to identify which implementation changed. The source manifest and module digests bind the result to the extracted build and checked Lean code.

The audit checks dispatch agreement for each event, including the optional observation. It combines each method's executable-versus-quoted certificate with case analysis over events. Both dispatchers use the same event mapping. Go extraction, method selection and that mapping remain trusted. Differential tests exercise ordering, observations, mixed payloads and target widths.

The event set is exactly the selected list. Other methods, Go driver logic, initialization code outside the model, concurrent calls, liveness and compiled binaries are outside the theorem. [Record restrictions](records.md) still apply. A user's Lean contract can be weaker than the example, so a successful check alone gives no universal conservation guarantee.
