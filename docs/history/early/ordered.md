# Milestone 2 · Ordered search and machine arithmetic
Historical, not current behavior.

> Historical report. The [consolidation checkpoint](../merged/consolidation.md) describes the current compiler, proof modules and limits. Internal implementation links below refer to the pre-consolidation revision.

Vergo checked six Go 1.26.12 standard-library models with Lean 4.22.0. The same proof files passed for linux/amd64 and linux/386. The CLI runs on the host and uses the selected architecture's Go source and type sizes. The 386 results are cross-target proofs.

## What the proofs establish

| Target | Checked property | Proof lines | amd64 | 386 |
|---|---|---:|---:|---:|
| [cmp.Less](../../../stdlib/cmp/Less.proof) | True exactly for strict unsigned order | 2 | 0.44 s | 0.41 s |
| [cmp.Compare](../../../stdlib/cmp/Compare.proof) | Exact −1, 0 or 1 according to unsigned order | 2 | 0.42 s | 0.41 s |
| [slices.IsSorted](../../../stdlib/slices/IsSorted.proof) | True exactly when every earlier value is at most every later one | 45 | 1.03 s | 1.05 s |
| [slices.Compare](../../../stdlib/slices/Compare.proof) | Exact sign of lexicographic order, including proper prefixes | 42 | 1.25 s | 1.17 s |
| [math/bits.Add64](../../../stdlib/math/bits/Add64.proof) | For carry-in 0 or 1, carry-out is a bit and sum + 2⁶⁴ × carry-out equals the mathematical total | 10 | 1.20 s | 1.12 s |
| [slices.BinarySearch](../../../stdlib/slices/BinarySearch.proof) | For sorted inputs, the lower-bound partition and exact membership flag, with a separate universal midpoint identity | 73 | 1.21 s | 1.28 s |

Times are individual observations from CLI tests, including source fingerprinting and Lean checking. They are indicative and exclude the initial Go build. Counts include tactic files only. Slice checks replay the respective comparator proof as well. All slice lengths must fit a target int. Slice contents must remain stable throughout execution.

## Replay

Build once in the repository root. Run the following commands with Go and Lean on PATH.

```sh
go build -o ./vergo ./cmd/vergo
./vergo check -profile ordered -spec less -pkg cmp -func Less -proof stdlib/cmp/Less.proof
./vergo check -profile ordered -spec compare -pkg cmp -func Compare -proof stdlib/cmp/Compare.proof
./vergo check -profile ordered -spec sorted -pkg slices -func IsSorted -proof stdlib/slices/IsSorted.proof -helper-proof stdlib/cmp/Less.proof
./vergo check -profile ordered -spec lex -pkg slices -func Compare -proof stdlib/slices/Compare.proof -helper-proof stdlib/cmp/Compare.proof
./vergo check -profile ordered -spec add64 -pkg math/bits -func Add64 -proof stdlib/math/bits/Add64.proof
./vergo check -profile ordered -spec binary -pkg slices -func BinarySearch -proof stdlib/slices/BinarySearch.proof -helper-proof stdlib/cmp/Less.proof
```

Prefix a check with `GOOS=linux GOARCH=386` to change target width. Run `go test -count=1 -v ./cmd/vergo -run '^TestOrderedChecks$'` for the full matrix. The [CLI](https://github.com/nickethier/vergo/blob/f74aefa71fadf5ada6dfaae5fabf83a59fb55a9c/cmd/vergo/ordered.go) uses `-spec` to select the expected signature and lowering for every action. Use `extract` to inspect JSON, `emit` to inspect Lean, or `validate` without proof flags to check model agreement alone.

## What changed

- [Comparisons](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/ordercmp/load.go) follow both sides of acyclic control flow and resolve phi values by predecessor. The frontend extracts the actual unary self-comparison used to test for NaN. Comparing a uint64 with itself discharges this branch. Floating-point order is outside the proof.
- [Signed scans](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/ordered/load.go) handle a descending adjacent comparison or an ascending two-slice comparison. IsSorted starts at −1 on empty input and exits before reading. Compare checks the second slice length before indexing it. Its invariant relates the remaining computation to the order of the two unconsumed suffixes.
- [Word expressions](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/word/load.go) retain instruction operands and both return registers. A Lean bit-vector model and an interpreter over registers agree for all inputs. Only the arithmetic postcondition requires a one-bit carry-in. The word width stays at 64 even on 386.
- [Binary search](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/bsearch/load.go) checks the actual midpoint conversions, back edges, final bounds test, equality and short-circuit tuple return. For a target width w the model divides the low w bits of the sum by two. Two nonnegative representable indices can sum past the signed maximum while staying below 2ʷ. The [midpoint contract](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/bsearch/spec.go) proves equality to lo + (hi − lo) / 2 for all ordered representable index pairs. The algorithm proof uses this identity to shrink the interval and stay in bounds. It proves termination within the length-plus-one budget. Logarithmic complexity remains open.

For each slice check the loader verifies the direct comparator target and operands. The CLI verifies the import in the build manifest and loads the comparator separately at the same width. The final Lean declaration includes translation agreement and the contract for both caller and callee. Evidence includes separate IR, model, certificate, contract and proof digests.

## Checks and limits

The [CLI tests](../../../cmd/vergo/ordered_test.go) compare 175 native Go observations with the functional and interpreted Lean forms. The [word suite](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/word/word_test.go) compares 128 native additions with the evaluator per target and checks selected boundary tuples in Lean. Translation controls hold the quoted program fixed and alter the renderer for each target.

[Search controls](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/bsearch/render_test.go) demonstrate that using a non-strict comparator returns (3, false) for key 3 in [1, 3, 3, 9]. An inclusive exit guard reaches an invalid read on empty input. Removing the guard entirely fails extraction. The [ordered scan controls](https://github.com/nickethier/vergo/tree/faf23f04857638a7331f4b8f1ef5f19bbcd688f4/internal/ordered/load_test.go) include swapped arguments, an altered prefix result, a fake comparator and writes.

These are proofs of generated models. Loading, specialization, SSA normalization, IR quotation, the interpreter definitions and the Lean environment remain trusted. The ordered slice frontends check specific control-flow shapes and reject unsupported variants. They do not handle general signed arithmetic, arbitrary call graphs, mutable views or arbitrary generic types. The proofs cover neither compiler intrinsics nor machine code.
