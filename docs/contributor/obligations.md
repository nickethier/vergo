# Proof guidance and the trust boundary

Run the following from the repository root with the pinned tools.

```sh
go build -o ./vergo ./cmd/vergo
./vergo obligations -profile scan -pkg slices -func Equal -spec equal > /tmp/equal.json
./vergo check -profile scan -pkg slices -func Equal -spec equal -proof stdlib/slices/Equal.proof
```

The first command after the build emits `obligations_generated`. It runs extraction and records build evidence without invoking Lean. The checker independently rebuilds the program and propositions from the Go source and approved contract. Only a successful check and axiom audit yields `model_proved`.

## Reading the packet

The [inventory](../../internal/core/obligations.go) walks entry, step and direct callees. A site ID describes its structural path, category and, where applicable, local check index. Bind it to the IR digest and program identity. Source moves and local renames can preserve IDs. Control-flow changes can invalidate them. A synthetic loop transition may point to its enclosing loop or function. Go lines and byte columns start at one.

| Equal site | What to establish |
|---|---|
| `entry.no.invariant` | Initial state after passing the length check |
| `step.yes.bounds.0` | Index in the first slice |
| `step.yes.bounds.1` | Same index in the second slice, using equal lengths |
| `step.yes.no.invariant` | Equality of the longer prefix after a match |
| `step.yes.no.progress` | The remaining length shrinks and the next visit fits the budget |
| `step.no.postcondition` | Exhausting the scan establishes equality |

`arg0` and `slot0` identify parameters and simultaneous loop slots in IR order. Static hypotheses describe types and branch conditions. A step assumes the invariant under construction. These are prompts for proof authors. The generator does not synthesize the invariant or establish a logical correspondence between a site and a particular Lean subgoal.

In ordinary loop models and the Go IR evaluator, each Go `int` operation wraps at the target width before any conversion or bounds check. For example, `uint64(MaxInt + len(xs))` with one element yields `uint64(MinInt)`. A negative wrapped subscript still fails the subsequent bounds check.

The [published scan, search and sorting contracts](../../internal/core/interface.go) retain their mathematical index projections. Inspect each rendered function's `Guards` and `MayReject`, including its callees. A proof of a successful result must discharge every reached representability guard. For example, the public Sort contract requires `2 * xs.length < Target.intLimit`. Agreement alone also holds when both translations reject an out-of-domain input.

On a failed check, inspect `lean_diagnostics` alongside the full `diagnostics` string. The [parser](../../internal/check/diagnostics.go) preserves the generated file, one-based line, zero-based column, severity, message and any recognizable case contexts and goals. Names refer to generated modules. Syntax errors and timeouts can lack goals. Proof failure is inconclusive about the Go behavior.

## Freezing a trial

Keep the verifier, source tree, toolchains and approved contracts under the reviewer's control. Freeze the build digest, IR, target and module hashes. The packet includes the Model, Target, Contract and Audit sources. Audit imports the future Proof module, so the packet alone is deliberately incomplete. For insertion sort, the packet also includes the hashed InsertionStep and InsertionFuel modules. Slot 0 selects the inner header when true. Slots 1 and 2 hold the signed indices, and slot 3 holds the current slice. The two inner exits both advance the outer cursor. Equal-pivot partitioning uses the same slots and includes the hashed Partition module. Its result pairs the signed split with the final slice. Ordinary partitioning adds the Ordinary module, which imports Partition. Its slots are the right-scan flag, initial-pass flag, two signed indices and current slice. Its result contains the signed pivot position, Boolean flag and final slice. Partial insertion includes PartialStep and its dependency InsertionStep. The first two Boolean slots encode the outer loop, scan, left shift and right shift as 00, 01, 10 and 11. Three signed slots carry the scan position, repair count and local shift cursor. The slice is last. For composed checks the reviewer must also supply the helper proof. Use a fresh working directory and only expose the task inputs and a proof submission channel. Lean sources are executable. Namespace isolation alone cannot sandbox them.

The [pilot](../history/research/m3/README.md) demonstrates one workflow. The raw and assisted arms received the same models, propositions and Lean diagnostics. Assisted sessions additionally saw the static inventory and a fixed list of Lean signatures. The JSON error parser is available separately. The experiment did not isolate its effect.

## Storage and unwinding

Storage checks appear at the operation that needs the guard. An allocation requires ordered length and capacity within the target signed integer range. A window requires ordered bounds through the source capacity, and a head read requires a nonempty visible prefix. Append requires a representable length. The exclusive length limit is 2^31 on a 32-bit target. Ordinary storage index addition wraps at the target int width. Its arithmetic obligation records the operation, and any subsequent allocation or window checks the wrapped value. Copy uses the shorter visible length and has no additional failure site.

For deferred cleanup, an ordinary exit points to the enclosing return. A path initiated by a panic points to that panic even when a deferred call recovers and execution ends at a synthetic return. The postcondition covers the entire outcome including the final cell.

## Audited return coverage

An ordinary contract may prove a fact about one map order or require that a model already returned successfully. Keep such proofs at `claim_scope: model`. To require a successful return throughout a nonempty represented domain, use `-coverage` with the single-function `auto` profile.

For example, build `vergo` as above and use the following files in [the stable range fixture](../../testdata/conformance/m43_range). In `Goal.lean` supply two predicates.

```lean
import Model
def Domain (_ _ : Nat) : Prop := True
def Post (a b r : Nat) : Prop := r = (a+b)%256
```

In `GoalProof.lean`, prove the generated contract.

```lean
import Contract
theorem proved : Contract := by
  refine ⟨⟨0,0,by simp [Domain]⟩, ?_⟩
  intro a b _ order
  cases order <;> simp [Post, implementation] <;> omega
```

```sh
cd testdata/conformance/m43_range
export GOWORK=off
../../../vergo obligations -profile auto -coverage -func Sum -contract Goal.lean
../../../vergo check -profile auto -coverage -func Sum -contract Goal.lean -proof GoalProof.lean
```

Inspect `return_coverage` alongside `build`, `ir_sha256`, `model_assumptions` and `render_interfaces`. It identifies the function, Model module digest, represented binders, synthetic choices, explicit fuel if any, generated proposition and its application. The Coverage module imports only Model. It fixes the following conditions before Lean loads authored declarations.

- Some represented input satisfies `Domain`. Both the witness and universal premise include the same bounds. Numeric values must fit the modeled range. Collections have length and element constraints. A Window includes visible data and spare elements within capacity bounds, with input origin and offset set to zero before borrowing.
- Every such input returns successfully for every synthetic order and growth policy in the interface. Neither `Domain` nor `Post` receives those choices.
- `Post` takes the represented inputs followed by the complete successful result, including any returned state. Multiple results use a tuple. Direct results are total. Checked options and storage must produce `some`. Explicit-fuel loops require a third definition `Budget` taking the same inputs as `Domain` and returning a Nat. The model must reach `.done` at that budget. Rejection, panic and exhaustion cannot discharge a return obligation.

Only a fresh successful `check` with the generated goal and axiom audit reports `claim_scope: model_return_coverage`. The final Audit checks the qualified application independently of the contract alias. Unknown representations, shared memory and receiver domains, and other outcome adapters are rejected. Existing manifest checks and cached reports retain their original scope.

A user can still choose a singleton domain or a weak postcondition. Review both predicates, including which state fields they constrain. A pass relies on the reported model assumptions, Go frontend, lowering, and representation choices. Agreement checks the executable and quoted models. It does not prove either captures all Go behavior. As with ordinary proofs, trust all supplied Lean code and its metaprogramming environment, including syntax extensions, elaborators and imports. The axiom audit cannot sandbox code or protect against malicious changes to elaboration.
