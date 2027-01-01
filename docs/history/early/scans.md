# Milestone 1 · Read-only slices
Historical, not current behavior.

> Historical report. The [consolidation checkpoint](../merged/consolidation.md) describes the current compiler, proof modules and limits. Internal implementation links below refer to the pre-consolidation revision.

**All five standard-library models passed on both target widths.** The [example commands](../../examples.md#verify-standard-library-slices) load the selected Go installation. The [contracts](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/spec.go) are independent of the names in the Go package. Each check requires Lean to establish agreement with the quoted IR and the selected result property.

## Results

| Function and proof | Required result | Tactic lines | linux/amd64 | linux/386 | Go vs IR cases |
|---|---|---:|---:|---:|---:|
| [Equal](../../../stdlib/slices/Equal.proof) | True exactly when lengths and elements agree | 36 | 1.49 s | 1.41 s | 14,654 |
| [Index](../../../stdlib/slices/Index.proof) | First equal position or −1 iff absent | 27 | 1.31 s | 1.12 s | 618 |
| [Contains](../../../stdlib/slices/Contains.proof) | True iff the key occurs | 11 | 1.65 s | 1.69 s | 618 |
| [Min](../../../stdlib/slices/Min.proof) | Least member, explicit panic on empty | 19 | 1.16 s | 1.22 s | 134 |
| [Max](../../../stdlib/slices/Max.proof) | Greatest member, explicit panic on empty | 19 | 1.12 s | 1.21 s | 134 |

Times are one observed CLI replay per target with a prebuilt verifier, Go 1.26.12 and Lean 4.22.0. They include loading, fingerprinting and Lean checking. Other tests ran concurrently. The two architectures select Go source and integer widths on one amd64 host. Native differential tests run on the host. Tactic lines exclude generated code and shared lemmas. Contains also checks the Index proof.

**Holdout.** The [freeze commit](https://github.com/nickethier/vergo/commit/92c8f8901feb8dd63844037800d8e2da37b9f4ff) includes support for both selection builtins, both contracts and a common reduction lemma. Max was first extracted and checked after the freeze. Its proof supplied the reversed order and max-specific selection facts. Both checks passed on the first attempt with the frozen executable. This tests reuse across two related reductions. It does not establish support for arbitrary folds.

## How it works

1. The [frontend](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/load.go) type-checks a concrete signature or instantiates the supported pair of generic parameters with `[]uint64` and `uint64`. It follows SSA edges, preserving the control flow before the loop, the slice argument for each read, and the simultaneous index and accumulator updates. An unobserved previous-index phi starting at −1 is normalized to a zero-based counter only after checking its uses and recurrence. A renamed range search and a counted loop lower to the same transitions.
2. The [validator](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/validate.go) checks types, argument identities, branch arms, slot scope, literal ranges and the one-call boundary. The [Go evaluator](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/eval.go) and [functional Lean model](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/render.go) distinguish successful values, explicit panic, invalid operations and step exhaustion. An absent key returns signed −1 directly. The visit budget is the first slice length plus one.
3. The [certificate](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/certificate.go) quotes entry and step as data. Lean checks agreement with a [separate interpreter](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/scan.lean) for entry, step, every fuel count and the initialized run. The caller's interpreter executes the interpreted callee. The functional caller uses the generated callee. The caller proof consumes the checked first-match summary.
4. The [CLI](../../../cmd/vergo/scan.go) binds a specification to the signature. The final checked declaration for Contains includes both contracts and both agreements. Evidence records the callee IR, model, contract, certificate and proof digests alongside the build manifest. Rechecking rereads the proofs and fingerprints the source again.

## Regression gates

- [Differential tests](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/differential_test.go) compare 16,158 native outcomes with IR execution. They also check 65 generated Lean examples against native Go. Inputs include nil and empty slices, overlapping views, duplicate values, a last-element mismatch and uint64 extremes.
- [Translation tests](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/scan/certificate_test.go) change only the executable model. All eight altered models compile and fail agreement. Examples include reading the wrong slice, weakening arithmetic or bounds checks, shortening the budget, changing the miss value and replacing an explicit panic with an invalid result.
- [CLI tests](../../../cmd/vergo/slice_test.go) replay the same proofs after source edits. A caller using `> 0` loses a match at position zero. A changed callee changes the caller’s evidence. A zero-initialized minimum fails the membership requirement on positive inputs. Failed proof attempts are inconclusive about correctness until a counterexample is established.
- Run `sh scripts/verify.sh` for the full suite and `go test -race -count=1 ./...` for race detection. For cross-target replay, build the CLI once for the host, then set `GOOS=linux GOARCH=386` or `GOOS=linux GOARCH=amd64` on the CLI invocation.

## Limits and next step

One natural loop may carry an int index and a uint64 accumulator. The call subset forwards unchanged arguments to one same-package index function and compares its result with an integer constant. Nested loops, arbitrary joins, recursion, mutation, callbacks and general signed arithmetic remain unsupported. The model distinguishes explicit panic from a failed guard. It omits panic payloads and recovery.

The theorem quantifies over stable slice contents with representable lengths. Naturals generalize uint64 values for equality, ordering and selection. Nil and empty have the same contents. Go loading, specialization, SSA normalization, quotation, interpreter semantics, contracts and the Lean environment remain trusted. The result does not certify a compiled binary.

The next [roadmap milestone](../../roadmap.md) needs signed descending counters, ordered helper calls, tuples and wrapping midpoint arithmetic. Start with `cmp.Less` and `slices.IsSorted` to expose the empty-slice index of −1 before tackling `slices.BinarySearch`.
