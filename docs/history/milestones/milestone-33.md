# Milestone 33 — Byte strings and rune iteration
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Original string model](milestone-15.md) · [Conformance package](../../../testdata/conformance/m33_strings/) · [Differential tests](../../../internal/core/string_operations_test.go)

Go compares strings as unsigned bytes. A range loop decodes Unicode scalars and reports the byte offset at which each scalar begins. These choices matter even for strings that look alike. Searching for `x` in `"\xffx"` yields offset 1. Searching in `"\ufffdx"` yields offset 3. Both strings start with a range value of U+FFFD.

## Contracts

| Go target | Property proved on linux/386 and linux/amd64 |
|---|---|
| [Copy](../../../testdata/conformance/m33_strings/verify/Copy.lean) | Convert a string through a byte slice and append the string form of a second byte slice. Splitting the result at the original byte length recovers both inputs, with the expected combined length. |
| [Before](../../../testdata/conformance/m33_strings/verify/Before.lean) | Strict comparison is lexicographic order on lists of unsigned bytes, including invalid UTF-8 and embedded zeros. |
| [Find](../../../testdata/conformance/m33_strings/verify/Find.lean) | For every budget, return the first matching rune's byte offset, return −1 on reaching the end, or report exhaustion while more inspection is needed. |

The SSA range iterator holds a byte cursor in an ordinary integer loop slot. The key and rune both read its previous value. A back edge stores the advanced offset. Each header visit costs one unit of fuel, including a final unsuccessful test. The existing branch and loop proofs carry the search state.

The [Lean decoder](../../../internal/core/Rune.lean) is a shared primitive of both translations. The search proof assumes its decoding and advancement rules. It does not establish a separate Go-to-Lean decoder equivalence theorem. The evaluator calls Go's UTF-8 library. Tests compare native string operations with fresh and JSON-restored evaluation and both Lean paths. They include overlong, truncated, surrogate and out-of-range encodings, successful multibyte matches and one visit too little. Out-of-range iterator operands in replayed IR return U+FFFD and leave the cursor unchanged.

## Limits

- The model assumes allocation succeeds and intermediate byte lengths fit the target's signed int. The evaluator rejects concatenations beyond 2²⁴ bytes as a resource limit.
- Converted slices expose stable, read-only bytes. Mutation, observable capacity and escaping slice results require a storage model. Returned strings are copied by the evaluator.
- A typed loop can consume one stable collection parameter. A range over an intermediate value that cannot be recovered at its header remains unsupported. String slicing retains the acyclic restriction.
- Source mutations reverse concatenation, accept equal inputs as strictly ordered and invert the rune match. A separate renderer mutation swaps append operands while keeping the quoted IR fixed.

## Replay

Run with Lean available and linux/386 binaries executable.

```sh
go test -count=1 ./internal/core -run 'TestString|TestControlAgreementMutants/swapped_string'
go test -count=1 ./cmd/vergo -run 'TestConformance/m(15|33)_strings'
```
