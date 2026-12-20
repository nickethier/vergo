# Milestone 43 — Stable map iteration

[Go probes](../../testdata/conformance/m43_range/probes.go) · [Contracts and proofs](../../testdata/conformance/m43_range/verify/) · [SSA lowering](../../internal/core/stable_range.go)

## What is proved

For every pair of byte values and every iteration order, Sum returns their sum modulo 256. First returns false when false comes first and true in the other order. Lean proves the negation of the claim that one particular key is always first. The two executions of the same Go function supply a concrete refutation independent of which order a particular runtime happens to choose.

## Model boundary

The root model appends a Boolean input selecting the first key to try. The Go function has no such parameter. Wire version 43 requires the MapOrder flag. The render interface records this convention, and verification reports it under map_order. The evidence digest binds the exact assumption, interface, IR and Lean model. A guarantee for Go must cover both values of that input. The verifier checks the supplied contract and does not insert this quantifier automatically.

The frontend handles a fresh local map[bool]uint8 made and ranged in the entry block. Constant-key initializations use the last value stored at each key. The two lists [false, true] and [true, false], filtered to present keys, cover exactly the permutations of any subset of this domain. Each Next consumes one remaining present key with its associated value or reports exhaustion. The frontend follows SSA extracts, resolved branches, simultaneous phi assignments, byte additions and early returns separately for each list. The resulting ordinary branch and scalar expressions are checked for agreement between executable and quoted Lean. The enumeration and SSA expansion are trusted lowering steps. Allocation is assumed to succeed.

Only direct, nongeneric root functions with scalar parameters and one scalar result use this convention. The frontend rejects calls, escapes, a second range, dynamic initialization keys, and writes after range begins, including writes through aliases, delete and clear. The mutation check covers even an empty map's unreachable body. Expansion shares the 1024-instruction map budget across orders. Exceeding it rejects extraction. Caller-owned maps, arbitrary key domains and concurrent mutation remain outside this iteration model.

## Replay

Run with Lean 4.22 and linux/386 execution support.

```sh
go test -count=1 ./internal/core -run 'TestStableRange|TestControlAgreementMutants/fixed_map_order'
go test -count=1 ./cmd/vergo -run 'TestMapOrderEvidence|^TestConformance$/^m43_range$'
```

The [oracle](../../internal/core/stable_range_test.go) compares native observations on linux/386 and linux/amd64 to fresh and JSON-restored IR and both Lean definitions. It checks both orders for each sum, including wraparound. For First it checks membership of native results and independently exercises both permitted outcomes. A source mutation repeats the first payload, changing Sum(1,2) from 3 to 2. A renderer mutation forces First to return false even under the true witness, leaving the quotation fixed. The mutated definition type-checks and fails agreement.
