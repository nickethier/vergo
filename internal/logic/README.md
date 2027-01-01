# L1 scalar obligations

The package implements the [versioned format and RuleOverflow vector](../../docs/design/logical-verification.md) using only the Go standard library. The compiler and experimental translator appear only in tests.

1. Build a Spec using earlier node indices. New validates every node, including dead code, and returns an immutable Obligation. It interns reachable expressions, preserves assumption order and sorts distinct dependency IDs. Duplicate dependencies are invalid.
2. Use ID for indexing and Bytes for canonical content comparisons. Spec and Bytes return independent copies. Decode requires the exact canonical encoding, including versions, sorted dependencies and no trailing data.
3. Supply claims to NewClosure in dependency order with their program and site origins. Lookup preserves multiple occurrences of the same claim. A closure requires one target width. It checks that referenced claims are present. L2 must still rebuild the required roots from the current sources and bind origins to the current manifest.
4. Eval accepts one unsigned value per input. Bool uses 0 or 1. Signed inputs use the unsigned bit pattern at their own width, so int8(-1) is 255. Out-of-width values are rejected. All inputs are checked even if a premise fails. A true implication on one assignment does not prove a universal goal or discharge its dependencies.

Canonical obligations use (1,1) for the original language and (2,2) when a reachable node or any input requires an [extended word sort or operation](extension.go). The encoder selects the version. A mismatched version is noncanonical even if the rest of the bytes parse.

Word arithmetic wraps at the declared width. Signedness controls comparison, right shift and the source extension of a conversion. Shift counts must be unsigned and can exceed the left operand's width. Boolean And and Or operate on total expressions. The condition generator preserves source short-circuit paths with conditional expressions and checks both branches.

Top-level lists and closure entries are limited to 65,536 items each. A wire message is limited to 4 MiB. The closure has a separate 4 MiB aggregate claim budget counting repeated occurrences. Treat errors matching ErrLimit as resource exhaustion. Never discard inputs to fit a limit.

## Reproduce

Run from the repository root.

```sh
go test -count=1 ./internal/logic
go test -run '^$' -bench BenchmarkNew -benchtime=500x -benchmem -count=3 ./internal/logic
go test -run '^$' -fuzz '^FuzzDecode$' -fuzztime 10s ./internal/logic
```

The differential test compares the evaluator with compiled Go for all byte pairs across four rules, both Boolean inputs and 121 boundary pairs for the 64-bit rule. It uses the pilot translation to populate Spec. These checks do not validate a future production condition generator.

BenchmarkNew includes validation, canonicalization, encoding and ID computation. The input starts with a Boolean argument. Each additional node compares the previous node with itself, exercising shared subexpressions. Sample medians of three runs on Linux amd64, Go 1.26.12, AMD EPYC 9V74 follow. The host was shared, so timing is indicative.

| Nodes | Time per construction | Wire bytes | Allocated bytes | Allocations |
|---|---:|---:|---:|---:|
| 3 | 1.75 µs | 73 | 424 | 5 |
| 1,025 | 526 µs | 10,293 | 187,383 | 12 |
