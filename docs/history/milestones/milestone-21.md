# Milestone 21 — closed interface dispatch
Historical, not current behavior.

The [fixture](../../../testdata/conformance/m21_dispatch/probes.go) calls the standard library's `sort.Interface` on two declared byte-slice types. Both expose the same data representation. Their `Less` methods order bytes in opposite directions.

| Target | Contract |
| --- | --- |
| First | Compare the first two bytes in the selected direction, panicking on fewer than two bytes. |
| Size | A nil interface takes the sentinel branch (7). Boxing a typed nil slice establishes a dynamic type and its length is 0. |
| Invoke | Calling Len on the nil interface panics. Calling it on a boxed nil slice returns 0. |

## Translation boundary

[SSA lowering](../../../internal/core/dispatch.go) associates each local box with its declared Go type and payload. The acyclic walker selects phi inputs on predecessor edges, keeping the dynamic type and value together even when both branches use identical slice layouts. Nil tests observe the presence of a dynamic type. An invoke on a nil interface emits a panic after earlier checks. Other invokes resolve a declared method using Go's method set, check its signature, and lower its actual SSA body with the payload as receiver.

This specialization is trusted frontend work. It produces ordinary branch, call and panic IR. The existing validator checks call references, arguments and effects. The evaluator and the two Lean traversals use these same resolved edges. Lean agreement checks the executable model against the quoted IR interpreter. The separate contracts give the expected results on all inputs in the model domain.

The supported boxes hold package-level non-generic named slices in acyclic, read-only callers. Visible contents must remain stable. The model equates empty and nil slice contents after unboxing. General interface inputs, assertions, comparisons between boxes, pointer receivers and dynamic writes such as Swap remain outside this subset. These examples verify calls through the interface, without proving the library sorting algorithm.

## Replay

Run from the repository root with Go and Lean on PATH.

```sh
go test -count=1 ./internal/core -run 'TestDispatchOracle|TestControlAgreementMutants/wrong_interface'
go test -count=1 ./cmd/vergo -run 'TestConformance/m21_dispatch'
```

The oracle checks 14 native observations per architecture against Eval and both Lean definitions. It also corrupts a callee reference to test validation. A separate executable-only mutation redirects a method call under a fixed quotation. The conformance challenges invert the method selection and invert a nil check, each with a native witness and frozen contract on linux/386 and linux/amd64.
