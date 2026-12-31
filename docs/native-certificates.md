# Native proof certificates

This L0 design specifies the L4–L6 handoff under the [shared contracts](logical-contracts.md). The first target is a small, auditable Go checker for equalities. A valid obligation can fall outside this calculus.

## L4 · Check a derivation

The checker receives an independently validated obligation and untrusted bytes. A v1 certificate contains the format version, expected ObligationID and a nonempty ordered list of steps. Each step contains a rule tag and exactly its listed operands. Expression references index the expected canonical DAG. Premise references index strictly earlier steps, starting at zero. No certificate can supply expressions, hypotheses, dependencies or executable code.

Every step derives a fact under the same ordered assumptions. For every input satisfying those assumptions, `Equal(a,b)` says that the two same-sort expressions have equal values and `Holds(p)` says the Boolean expression evaluates to true. The kernel reconstructs the facts and checks all sorts, indices and side conditions. Matching expressions requires identical canonical nodes.

| Rule and operands | Required match | Derived fact |
|---|---|---|
| `assume(i)` | Assumption at index i is p | Holds(p) |
| `refl(a)` | a is any node | Equal(a,a) |
| `symm(i)` | Step i derives Equal(a,b) | Equal(b,a) |
| `trans(i,j)` | Steps derive Equal(a,b) and Equal(b,c) in order | Equal(a,c) |
| `doubleNot(a)` | a is not(not(x)) | Equal(a,x) |
| `cancel(a)` | a is sub(add(x,y),y) at one BV width | Equal(a,x) |
| `eqTrue(p,i)` | p is eq(a,b) and i derives Equal(a,b) | Holds(p) |

Double negation follows by the two Boolean cases. Cancellation follows from addition and subtraction modulo the same power of two, including overflow. Neither rule permits erasing a guard or changing a comparison.

Require the last fact to be Holds of the exact expected conclusion. Reject unused steps, unknown fields or tags, duplicate fields, trailing bytes and malformed references. Bound bytes, allocations and step count before allocation. Traverse iteratively, polling cancellation. Budget exhaustion leaves the attempt unresolved. An invalid derivation is invalid evidence. Only a successful check yields a native Check for the exact artifact bytes and expected obligation.

### Worked example

For [RuleInverse](../internal/proofbench/testdata/scalar/scalar_test.go), let x and y be BV8 inputs, a be sub(add(x,y),y) and p be eq(a,x). There are no assumptions. Symbols below stand for canonical node indices.

| Step | Instruction | Reconstructed fact |
|---|---|---|
| 0 | `cancel(a)` | Equal(a,x) |
| 1 | `eqTrue(p,0)` | Holds(p) |

The same two steps work at BV64 with that obligation's own ID and node references. Replacing the second y with x invalidates step 0 even when the producer recomputes the ID.

## L5 · Produce candidates

Start with deterministic matching from the conclusion backwards. Search for a matching assumption or decompose equality and try the rules above in a fixed order. Bound transitivity search and memoize visited pairs. Emit only the reachable derivation in premise order. Return unknown on search exhaustion. Keep search, simplifiers, external solvers and cached artifacts outside the checker. A concrete failing assignment follows the witness path.

## L6 · Replay in Lean

The replay adapter independently decodes the exact certificate and reconstructs the expected theorem from the obligation. Introduce the ordered inputs and assumptions. Translate each step in sequence into a typed Lean proof using the corresponding hypothesis, equality operation or reviewed Boolean or fixed-width lemma. Check each intermediate proposition, premise reference and the final theorem against the reconstructed obligation. Require kernel acceptance and the [axiom audit](obligations.md). Bind the lean-replay Check to both the Lean artifact and original native certificate digests. Solving the theorem afresh qualifies only for a lean Check.

Both paths rely on extraction, condition generation and policy enforcement. Native checking trusts the decoder, validator, kernel and Go execution. Replay additionally relies on faithful translation, Lean and the audited environment. Neither establishes the correctness of shared lowering.

## Acceptance tests

- L4 accepts hand-built derivations for every rule. Mutate widths, IDs, hypothesis indices, premise order, final nodes and lengths. Fuzz decoding under bounded resources.
- L5 checks RuleFlip and both inverse widths without Lean. RuleOverflow must never yield accepted evidence. Confirm a witness such as (255,1) against Go before reporting refutation.
- L6 replays every positive fixture. Reject a stale certificate digest, substituted theorem, unauthorized axiom or skipped step, even if the goal is independently provable.
