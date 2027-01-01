# Milestone 38 — Function values in a search loop
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go wrappers](../../../testdata/conformance/m38_search/probes.go) · [Contracts and proof](../../../testdata/conformance/m38_search/verify/) · [Conformance](../../../testdata/conformance/m38_search/suite.yaml)

Each wrapper calls the installed [slices.IndexFunc](https://github.com/golang/go/blob/go1.26.12/src/slices/slices.go) on a byte slice. Replay used Go 1.26.12 and 1.27.5. Named supplies a package function that finds the first nonzero byte. Method binds a Threshold value to find the first smaller byte. Capture closes over the target byte to find its first occurrence.

## Claims

The generated agreement theorem relates executable and quoted Lean for arbitrary fuel. Independently, the [shared proof](../../../testdata/conformance/m38_search/verify/SearchProof.lean) uses List.findIdx to specify the first match, mapping the list-length sentinel to −1. It handles every list whose length fits the selected Go int and every threshold or target. With a budget of length plus one, each unsuccessful comparison advances the cursor and shortens the remaining suffix. The proof uses the length bound to rule out signed cursor wraparound. The last visit exits on an empty suffix. The generated stability theorem covers larger budgets.

## Lowering and limits

The trusted frontend uses go/types and SSA to identify the concrete generic helper, the supplied function and the environment. It lowers the helper's actual body. No library name selects the algorithm. The final function parameter must be called directly. A method wrapper resolves to a declared scalar value method with its saved receiver in argument zero. A literal uses the existing single-initialization capture check and appends its environment after the explicit arguments. Loop predicates must pass the existing total scalar helper check.

A root can forward a loop in tail position when its only checked operation is the call, and the arguments including the environment occupy exactly the wrapper's input slots. The loop becomes the root frame, with no extra fuel cost. The IR and render interface retain the wrapper identity, the inlined loop's qualified name and its ordered type arguments. Predicate calls retain their own sites and callee bodies.

[Negative cases](../../../testdata/conformance/m38_search/rejected.go) use a local generic range loop. Unknown and nil callbacks, and post-call arithmetic are rejected. Dynamic dispatch among functions, arbitrary escaping closures, standalone scalar method roots and nested callback loop frames remain outside this subset. [Milestone 94](milestone-94.md) added literals that change a number, as in `Mutable`. [Milestone 62](milestone-62.md) added predicates that can panic, and [Milestone 67](milestone-67.md) added pointer receivers on a number.

## Replay

The [oracle](../../../internal/core/search_callback_test.go) checks 21 observations per wrapper on each of linux/386 and linux/amd64. It compares native Go with fresh and JSON-restored evaluation and both Lean definitions, including the last insufficient budget. A missing environment must fail IR validation. Swapping the executable method operands must break agreement with the unchanged quotation. Separately, changing less-than to less-than-or-equal changes Method([1,0], 1) from 1 to 0. Inverting equality changes Capture([2,1], 1) from 1 to 0. Both source mutants must fail the original proof.

```sh
go test -count=1 ./internal/core -run 'TestSearchCallback|TestClosure|TestCompositionOracle'
go test -count=1 ./cmd/vergo -run TestConformance/m38
```
