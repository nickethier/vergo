# Phase 1 · Acyclic scalar verification
Historical, not current behavior.

> Historical report. The [consolidation checkpoint](../merged/consolidation.md) describes the current compiler, proof modules and limits. Internal implementation links below refer to the pre-consolidation revision.

## What the CLI accepts

Select one Go package with `-pkg` and a package-level function with `-func`. The working directory defaults to the current package. The verifier uses the active Go build configuration, with the standard Go package driver. Both `check` and `witness` expect a package rather than a file list. Use a stable checkout with reviewed code, contracts and tactics.

| Feature | Scope |
|---|---|
| Signature | Zero or more bool or uint64 parameters and one bool or uint64 result, including type aliases |
| Arithmetic | Addition, subtraction and multiplication modulo 2^64, integer division and remainder with an explicit zero-divisor outcome |
| Decisions | Comparisons, Boolean negation, short circuiting, nested branches, joins and multiple return sites |
| Outside scope | Cycles, calls retained in SSA, methods, generics, pointers, slices, shared state, other widths, named scalar types, bitwise operations, multiple simultaneous results and explicit panic/recovery |

The boundary applies to the resulting SSA. Go may fold constant expressions or remove unreachable source constructs. Diagnostics use SSA positions or fall back to the function declaration. Package initialization and caller behavior are outside the function contract.

## How verification works

1. [Frontend](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/frontend) loads typed Go with x/tools v0.50.0. It assigns numeric IDs to parameters, constants and instruction results. Each incoming edge carries a vector of arguments for the destination's phi nodes.
2. [IR v1](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/ir) checks block and edge arity, reachability, acyclicity, unique definitions, dominance, operation signatures and typed argument binding. A Go evaluator is an independent execution path for differential tests. Edge arguments are evaluated before rebinding.
3. [Lean emitter](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/lean) defines each block as a local function in reverse topological order. Each receives its phi arguments and live values. A division guard runs when its block executes, even if the quotient is unused. Arithmetic is explicit in the emitted term.
4. [Checker](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/check) constructs the theorem and checks the supplied tactic body in a fresh directory. The CLI requires Lean 4.22.0, uses a 60-second timeout for Lean, promotes warnings to errors and checks the transitive axioms of the target. Only propext, Classical.choice and Quot.sound are allowed.
5. [Evidence](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/evidence) fingerprints build configuration, selected files, module metadata and dependency sources. The CLI rechecks the manifest and contract/proof files after a successful Lean run. No result cache is used. An edit followed by an immediate revert during a run could evade before/after checks. Use an immutable checkout for review.

**Design choice.** The executable Go IR and the generated Lean block functions are separate implementations. The pilot used a small deep embedding for the capacity predicate. Phase 1 emits direct Lean definitions so one block can serve multiple predecessors without enumerating paths. There is no machine-checked equivalence between these definitions and Go SSA. This is a deliberate assurance limit. A next experiment should define an independent Lean execution relation for IR v1 and validate block lowering against it.

## Writing contracts

The [Fits contract](../../../examples/scalars/Fits.json) is representative.

```json
{
  "inputs": ["uint64", "uint64", "uint64"],
  "result": "bool",
  "post": "out = .flag (decide (x1 + x2 ≤ x0))"
}
```

Input names are positional. Every xi is a Lean Nat with hypothesis hi restricting it to the full Go domain. Booleans are encoded as 0 or 1. The theorem binds out to the generated implementation. Postconditions are single-line Lean propositions over out, inputs and standard definitions. Outcomes are `.number n`, `.flag b` and `.divideByZero`. Specify the entire outcome where possible. A weak or vacuous proposition can still be proved. The proof file contains tactics without the opening `by`. Use `emit` with both files to inspect the entire declaration before accepting it.

Treat Go source, build inputs, contracts and proofs as trusted executable inputs. Filters reject common placeholders and unexpected declarations. They are not an isolation boundary for arbitrary Lean code. Review the contract independently and restrict changes to it during proof work.

| Operation | Successful result |
|---|---|
| extract | Validated JSON IR, with version, types and source positions |
| emit | Lean model, optionally followed by the generated theorem and supplied tactics |
| check | model_proved when Lean accepts the universal theorem and audit |
| witness | model_refuted when Lean decides the negated contract on supplied inputs |

Both affirmative checks exit zero. Inspect the action and status in automation. An unsupported function or unresolved theorem exits nonzero. A failed witness attempt cannot establish universal correctness. A failed proof cannot establish a defect. Witness inputs and numeric evaluator outcomes use decimal strings in JSON to preserve 64-bit precision. The command validates a supplied witness and does not search for one.

## Verification record

The Phase 1 suite ran on linux/amd64 with Go 1.26.12 and Lean 4.22.0. Cases are maintained in code so changes can be replayed.

| Test | Evidence |
|---|---|
| [Independent execution](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/differential) | 8,192 native Go vs IR comparisons across eight functions, plus 88 native observations checked as Lean examples. Includes overflow, simultaneous assignment, short circuiting and unused division. |
| [CLI](../../../cmd/vergo/main_test.go) | Fits and FitsRewrite share one exact contract and proof. Grant proves a bounded award over three return paths. Quot proves the zero-divisor case and ordinary division. FitsWrap fails the original proof and has a checked witness. |
| [Change replay](../../../cmd/vergo/main_test.go) | A temporary module introduces a maximum function. Two equivalent bodies pass unchanged proof files, a minimum implementation fails and a loop is rejected. Each edit changes the manifest. |
| [Malformed inputs](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/ir/validate_test.go) | Negative checks cover invalid control flow, types, value scope and branch arguments. Contract tests reject duplicate fields, mismatched signatures, placeholders and unexpected axioms. |

The research prototypes live under a separate Go module so historical experiments do not become dependencies of the CLI. Their [original reports](../../../research/results) document the experiments leading to this implementation.
