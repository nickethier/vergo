# Milestone 40 — Closed interface values

[Go probes](../testdata/conformance/m40_interfaces/probes.go) · [Proofs](../testdata/conformance/m40_interfaces/verify/) · [Suite](../testdata/conformance/m40_interfaces/suite.yaml)

These local examples exercise the Go interface rules. The generated agreement theorem checks the executable Lean definition against the quoted interpreter. Separate proofs cover every input to five functions on linux/386 and linux/amd64.

| Function | Contract |
| --- | --- |
| Dispatch | A value method returns n. A pointer method reads a store made after boxing and returns n + 1 modulo 2⁶⁴. |
| Switch | A nil interface yields 1, a record yields its field and a boxed nil `*Cell` yields 2. The pointer case checks the asserted pointer for nil. |
| Assert | A successful comma-ok assertion returns the record field. A mismatch adds one to the zero record's field and returns 1. |
| Equal | Two boxed values compare by field. A pointer and a record compare unequal even with the same field. |
| Alias | Two boxes containing the same pointer compare equal. Separate allocations with identical contents compare unequal. |

## Trusted translation and limits

The [frontend](../internal/core/dispatch.go) resolves interface phis on each predecessor path in acyclic control flow. It retains the Go dynamic type and either an immutable record value or an SSA allocation identity. A typed nil retains its type and has no allocation. A nil interface has neither. Concrete assertions and type switches lower to ordinary values, comparisons and branches. Equality uses Go type identity before comparing records or allocation identities. No interface token survives in the IR.

Method lookup uses the Go method set and requires a declared implementation with one result. A non-nil local pointer supplies the current record at the call site. The existing read-only receiver analysis and IR validator check the leaf method before its receiver becomes a value argument. This discharges the non-nil assumption locally. Local addresses may be boxed, initialized and accessed through direct fields. A direct scalar field guarantees that separate allocations have nonzero size.

The [negative cases](../testdata/conformance/m40_interfaces/rejected.go) cover open interface parameters, invoking a typed nil pointer, single-result assertions, mutating methods, zero-size pointer identity and dereferencing an asserted pointer. Pointer assertion results support nil tests only. Pointer methods take no explicit arguments. The new record domain uses named records with scalar leaves. Existing named slice dispatch remains available, and comparing interfaces containing the same uncomparable slice type stays unsupported.

## Replay

Replay passed under Go 1.26.12 and 1.27.5 with Lean 4.22.0. The [oracle](../internal/core/interface_values_test.go) compares 20 native observations per function and architecture with fresh and JSON-restored evaluation, executable Lean and quoted Lean. Inputs include zero, the high bit and the largest uint64. Replacing a dispatch target with the other record's method must fail validation. Changing addition by one to addition by two only in executable Lean must break agreement.

The suite changes the store in Dispatch(7, true), taking the result from 8 to 1. Inverting the nil check in Switch(9, true, true) changes 2 to 3. Each source mutation must fail its original contract proof.

```sh
go test -count=1 ./internal/core -run 'TestInterfaceValues|TestDispatchOracle|TestReadOnlyReceiver|TestReceiverBoundary|TestRecord'
go test -count=1 ./cmd/vergo -run 'TestConformance/m40|TestConformance/m21/scan'
```
