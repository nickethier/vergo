# Milestone 36 — Pointer identity across branches
Historical, not current behavior.

[Go probe](../../../testdata/conformance/m36_pointers/probes.go) · [Lean contract and proof](../../../testdata/conformance/m36_pointers/verify/) · [Challenges](../../../testdata/conformance/m36_pointers/suite.yaml)

`Select` chooses the first pointer when the first flag is true, otherwise the second when the second flag is true, otherwise the third. It saves the pointer in a local link. If that field is nil, it points the link to a fresh cell holding 7. The function increments the linked cell and returns its new value.

For example, suppose the input identities are 1, 2, 1 and the snapshots hold 4, 9, 12. Selecting the third pointer returns 5. The final snapshots hold 5, 9, 5 because the first and third pointers share the first snapshot. With identities 1, 2, 0, the same choice returns 8 and preserves all three input snapshots, including the placeholder 12.

## Boundary and trust

Wire tag 36 takes three target-width identity tokens, three snapshots in argument order and any scalar arguments. Zero denotes nil. Success returns the scalar results followed by all three snapshots. The caller excludes concurrent access and allocation failure. The CLI records these assumptions under `memory_triple` and checks the three input and result record domains during receipt replay.

[Lowering](https://github.com/nickethier/vergo/blob/f74aefa71fadf5ada6dfaae5fabf83a59fb55a9c/internal/core/triple.go) considers nil, each previously seen live object and a fresh identity in turn. This gives 15 partitions. Each pointer join selects the incoming reference on the actual predecessor. Local allocation sites have distinct identities in the acyclic body. Loading a reference field saves the identity at that instruction. Reassigning the field leaves previously loaded references intact. Writes update the current snapshot at the selected root. These references disappear before serialization.

The [shared snapshot validator](../../../internal/core/memory.go) checks identity isolation, canonical reads, nil placeholders and agreement of aliased results. SSA extraction, allocation freshness, matching joins to predecessors and lowering field accesses remain trusted. The Lean agreement theorem compares the executable code with an independent interpretation of the lowered IR. The contract separately specifies the increment, wraparound and final state for every input.

## Scope

This entry point accepts non-generic package functions with three leading pointers to the same nonzero-sized named record. Caller snapshots may contain nested value records. Local link records hold direct references to objects of the input type. The model excludes reference fields in caller snapshots, escaping addresses, calls, loops, pointer results and partial arithmetic. It supports a nil input fault before any externally visible store and rejects a possible nil dereference after such a store.

## Replay

The [oracle](../../../internal/core/triple_test.go) compares 60 native observations per architecture against fresh and JSON-restored evaluation and both Lean definitions. These cover all 15 partitions, all four flag pairs, conflicting alias snapshots and unsigned wraparound. Source challenges redirect a branch and alter the local initializer. An executable-only increment mutation must break agreement. Other tests corrupt the serialized partition, post-state and receipt.

With Go 1.26.12, Lean 4.22.0 and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestTriple|TestMemory|TestWriter|TestMutable'
go test -count=1 ./cmd/vergo -run 'TestTripleEvidence|TestMemoryPairEvidence|TestConformance/m36'
```
