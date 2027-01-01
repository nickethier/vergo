# Milestone 43 — Stable map iteration
Historical, not current behavior.

[Go probes](../../../testdata/conformance/m43_range/probes.go) · [Contracts and proofs](../../../testdata/conformance/m43_range/verify/) · [SSA lowering](../../../internal/core/stable_range.go)

## What is proved

For every pair of byte values and every iteration order, Sum returns their sum modulo 256. First returns false when false comes first and true in the other order. Lean proves the negation of the claim that one particular key is always first. The two executions of the same Go function supply a concrete refutation independent of which order a particular runtime happens to choose.

## Model boundary

The root model appends a Boolean input selecting the first key to try. The Go function has no such parameter. Wire version 43 requires the MapOrder flag. The render interface records this convention, and verification reports it under map_order. The evidence digest binds the exact assumption, interface, IR and Lean model. A guarantee for Go must cover both values of that input. The verifier checks the supplied contract and does not insert this quantifier automatically.

The frontend handles a fresh local map[bool]uint8 made and ranged in the entry block. Constant-key initializations use the last value stored at each key. The two lists [false, true] and [true, false], filtered to present keys, cover exactly the permutations of any subset of this domain. Each Next consumes one remaining present key with its associated value or reports exhaustion. The frontend follows SSA extracts, resolved branches, simultaneous phi assignments, byte additions and early returns separately for each list. The resulting ordinary branch and scalar expressions are checked for agreement between executable and quoted Lean. The enumeration and SSA expansion are trusted lowering steps. Allocation is assumed to succeed.

Only direct, nongeneric root functions with scalar parameters and one scalar result use this convention. The frontend rejects calls, escapes, a second range, dynamic initialization keys, and writes after range begins, including writes through aliases, delete and clear. The mutation check covers even an empty map's unreachable body. Expansion shares the 1024-instruction map budget across orders. Exceeding it rejects extraction. Caller-owned maps, arbitrary key domains and concurrent mutation remain outside this iteration model.

## Independent orders

[Three-key probes](../../../testdata/conformance/m43_range/orders.go) · [Oracle and mutants](../../../internal/core/stable_orders_test.go)

Every dynamic traversal of the map now has its own synthetic witness, appended after the Go parameters in execution order. A traversal nested in a loop gets a fresh witness on each execution. Keys may be bool or uint8 constants, at most four of them, with uint8 values. A witness numbers the orders of the key set lexicographically from 0. Two or fewer keys use a Boolean witness that selects the last order when true. Larger sets use a byte, and every value past the last order number selects the last order, so every value of the witness type is admissible and a portable claim quantifies over the whole type. Expansion shares a budget of 8192 instructions across all orders and traversals.

The IR and render interface record `map_traversals` and `map_keys`, and the receipt reports the `map_orders` assumption in place of `map_order`. Validation requires the witnesses to be the trailing inputs of the recorded type and to occur only as branch tests against order numbers, starting at the entry. A witness can therefore never flow into a value or stand in for a caller input. Return coverage quantifies every witness as a universal choice. A single traversal of a Boolean map keeps the historical form, so the Sum and First IR, models and proofs are unchanged.

Sum3 proves the total for all six orders of three payloads. Order proves that its base-4 encoding of the visited keys takes exactly the six permutation values and that no first key is fixed. Twice proves that equal choices agree and that some pair of choices disagrees, which refutes a reused choice. Committed proofs fail against an IR mutant whose second traversal reuses the first witness and against an executable model with a fixed first key. Validation rejects a witness leaked into a value, a caller input in its place, a changed traversal or key count, and a comparison with the last order number. Writes after the first traversal begins remain rejected, including writes between traversals, as do a fifth key, a second map, dynamic keys, other key types and division.

## Replay

Run with Lean 4.22 and linux/386 execution support.

```sh
go test -count=1 ./internal/core -run 'TestStableRange|TestStableOrder|TestControlAgreementMutants/(fixed_map_order|swapped_order_payload)'
go test -count=1 ./cmd/vergo -run 'TestMapOrders?Evidence|TestReturnCoverage|^TestConformance$/^m43_range$'
```

The [oracle](../../../internal/core/stable_range_test.go) compares native observations on linux/386 and linux/amd64 to fresh and JSON-restored IR and both Lean definitions. It checks both orders for each sum, including wraparound. For First it checks membership of native results and independently exercises both permitted outcomes. A source mutation repeats the first payload, changing Sum(1,2) from 3 to 2. A renderer mutation forces First to return false even under the true witness, leaving the quotation fixed. The mutated definition type-checks and fails agreement. The three-key oracle does the same for Sum3, Order and Twice, including witness values past the last order. A second source mutation repeats the first payload in Sum3, and a renderer mutation changes the second key of the first order.
