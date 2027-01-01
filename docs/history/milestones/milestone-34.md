# Milestone 34 — Local maps and counting loops
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go probes](../../../testdata/conformance/m34_maps/probes.go) · [Proofs](../../../testdata/conformance/m34_maps/verify/) · [Lowering](../../../internal/core/local_maps.go)

A lookup returns a typed zero both when a key is absent and when its stored value is zero. Only the second lookup reports presence. A nil map behaves like an empty map for lookup, deletion and clear, but assigning even a zero value panics.

## Verified properties

The conformance suite checks translation agreement and each property independently on linux/386 and linux/amd64.

| Target | Contract |
|---|---|
| Count | For byte slices of length below 2³¹, the returned uint16 is the number of occurrences of the requested byte modulo 2¹⁶. |
| Tags | After n increments to the one-byte string containing 0xff, the count is n for that exact byte string and zero for every other query. |
| Words | Incrementing a second string changes the first string's uint8 count only for equal keys. Wrapping from 255 to zero preserves presence. |
| Remove | Deleting a different integer key preserves a stored int32 zero. Deleting the same key or clearing the map removes it. |
| Nil | Writing panics. Deletion and clear leave the queried key absent. |

The loop contracts quantify over every fuel budget. Each iteration consumes one visit, and the final exit test costs one more. Count uses the common signed length bound of the two targets. Its proof relates the running accumulator to the count in the unprocessed suffix.

## Translation and trust boundary

Acyclic code can use local maps with integer, Boolean or byte-string keys and values. The frontend keeps a separate history per SSA allocation, shared by direct aliases. A lookup searches newest to oldest, comparing keys using ordinary typed equality. Deletion stops the search at an absent entry. Clear discards the history. An earlier lookup keeps its original result. The frontend retains checks for computations whose results are later discarded, including division before a clear. Map expansion uses the existing 1024-unit limit, charging instruction tails and history visits.

For functions with loops, the frontend checks all uses of each allocation before replacing it by one numeric slot in the [loop plan](../../../internal/core/loop_plan.go). Ordinary reads must use a single fixed parameter key. A different key may be read only in a consecutive, single-use lookup, constant addition and store to that same map and key. Equality with the observed key guards each store. Thus an unrelated count can never affect a later observation or a branch. Cross-key transfers, comma-ok, deletion and clear in this loop subset are rejected. The loop payload must be an integer other than Go int. Existing collection limits apply, including one stable collection input.

Both reductions are trusted Go SSA lowering steps. The IR and Lean proofs start after allocation and map operations have been reduced to ordinary values, branches and loop transitions. Assume allocations and growth succeed and all represented sizes fit the target. Make's optional size hint does not affect the initial contents. The model erases the hint after evaluation and makes no resource or allocation-failure claim. No map internals or hash iteration order are exposed.

General map parameters and escapes remain outside this subset. [Milestone 18](milestone-18.md) still handles caller-visible Boolean-keyed snapshots. The probes reject an order-sensitive range. [Milestone 99](milestone-99.md) later accepted Cross, a loop that reads one key to update another.

## Replay

With Lean and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestLocalMap|TestMaps|TestMapBranchComposition|TestControlAgreementMutants/inverted_local'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m34_maps$'
```

The [oracle](../../../internal/core/local_maps_test.go) compares 104 native observations with fresh and JSON-restored IR and both Lean definitions. It also checks one visit too little. Five source mutations challenge the original contracts with native witnesses. A separate renderer mutation inverts key equality while leaving quoted Lean fixed.
