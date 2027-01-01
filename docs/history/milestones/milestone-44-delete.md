# Milestone 44 — slices.Delete
Historical, not current behavior.

[Wrapper](../../../testdata/conformance/m44_delete/probes.go) · [Contract and proof](../../../testdata/conformance/m44_delete/verify/) · [Challenges](../../../testdata/conformance/m44_delete/suite.yaml) · [Replay tests](../../../internal/core/delete_test.go)

The wrapper calls the installed `slices.Delete[[]uint64, uint64]` on a private copy with length and capacity equal to the input length. Two other slice lengths supply independent nonnegative bounds. This lets the storage interface cover every valid interval, including the empty interval at the end.

| Go revision | SHA-256 of installed src/slices/slices.go |
| --- | --- |
| [go1.26.12](https://github.com/golang/go/blob/go1.26.12/src/slices/slices.go) | `8f2f5990f2189d57e530ddb8bf8224bab3e28e12d5da9f44e6d082c94228adcf` |
| [go1.27.5](https://github.com/golang/go/blob/go1.27.5/src/slices/slices.go) | `f31f8ff279a51850aa90f3cbf60f06eaf6d5452889e2b015043c91ccb3e5d403` |

## Claims

The agreement theorem equates executable and quoted Lean for all windows and growth policies. Both use the same storage primitives. The separate contract proof shows that for input length fitting Go int and bounds i ≤ j ≤ len(x), the returned window contains the first i elements followed by the suffix starting at j. It has private origin, offset zero and exactly j − i spare cells, all zero. The appended suffix fits in the available capacity. For invalid intervals the model returns none at the full slice check, including equal bounds past the end. No loop budget is involved.

## Trusted lowering and limits

The [storage frontend](../../../internal/core/storage.go) follows a direct generic tail call from a single-block wrapper. It binds a private root and two integer expressions to the generic origin's SSA parameters, using go/types for the concrete signature and slice conversions. The same instruction walker handles the wrapper and helper. This fixture instantiates `[]uint64` and `uint64`. [Typed helper binding](../merged/consolidation.md#storage-helpers-and-saved-slice-windows) also accepts non-generic helpers, different parameter counts and reordered slice and scalar inputs. The helper identity and ordered type arguments appear in the IR and render interface. No library name selects the behavior.

The new clear operation requires a checked window starting at the length of a local subwindow append result, immediately followed by return of that result. It zeroes only the specified prefix of spare capacity. Validation checks that the window and length reference the same append and that its bounds check dominates the use. The model trusts SSA extraction, private ownership tracking, snapshot semantics for overlapping append, and sufficient allocation resources. The evaluator retains the existing storage size limit.

Borrowed writes and clears of visible data are rejected in the fixture. Negative bounds, arbitrary caller aliases, input capacity beyond the private copy, nil identity, other element types and exact panic payloads are outside this claim.

## Replay

Run under each listed Go toolchain with Lean 4.22.0 and linux/386 execution available.

```sh
go test -count=1 ./internal/core -run 'TestDelete|TestStorage'
go test -count=1 ./cmd/vergo -run TestConformance/m44_delete
```

On linux/386 and linux/amd64, 19 valid observations per width compare native Go, fresh and JSON-restored evaluation and both Lean definitions through capacity. Three invalid intervals compare native panic, the evaluator's bounds panic and Lean absence. Corrupting the clear start must fail validation. For the executable-only mutation removing the clear, the test proves the negation of agreement using [7, 8] and interval [0, 1). The obsolete cell contains 8 instead of 0. The source challenge replaces the upper bound with the lower bound under the original contract. For [7, 8] and interval [0, 1), the mutant keeps both elements instead of returning [8].
