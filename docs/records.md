# Value structs and value methods

Use `-profile auto` and select a declared method by its Go type and name. From the repository root, inspect the generated interface first.

```sh
go run ./cmd/vergo emit -profile auto -pkg ./examples/records -func State.Step
go run ./cmd/vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

[State.Step](../examples/records/state.go) calls `Policy.Allows` and updates a copy of the receiver. The [contract](../examples/records/Step.lean) specifies both branches. A rejected request returns the original state, including its counter. On acceptance the remaining quota drops by exactly the cost, the counter increments modulo the target word size and the frozen flag stays unchanged. The [proof](../examples/records/StepProof.lean) splits on the two flags and the cost bounds. Changing the policy's inclusive limit to an exclusive one breaks the proof.

The same contract also [checks arbitrary sequences of calls](invariants.md) against an independent ledger.

## Writing a contract

Import `Model` and open `GoRecords`. The receiver comes first, so `implementation s p cost` models `s.Step(p, cost)`. The model also contains the called method under `Callee0`. Multiple results use Lean products. For this example the generated interface is equivalent to

```lean
-- linux/amd64
structure GoRecords.State where
  f_Remaining : BitVec 64
  f_Accepted : BitVec 64
  f_Frozen : Bool
```

The extractor records fields in declaration order, including unexported fields. Each package-level named struct has a package-qualified identity in the IR. The renderer shares declarations across the call graph and numbers name collisions in sorted identity order. Anonymous types start at `Anonymous`. Inspect `emit` for the exact suffixes. Field projections use `f_` and the original spelling, with `blank0`, `blank1`, etc. for blank fields at those positions.

| Go field or argument | Lean representation in a record graph |
| --- | --- |
| bool | Bool |
| uint8, byte | BitVec 8 |
| uint32 | BitVec 32 |
| uint64 | BitVec 64 |
| uint | BitVec 32 or BitVec 64 according to GOARCH |
| int | Int with target-width wrapping for addition, subtraction and multiplication |
| []uint64 | List (BitVec 64) |

When writing a contract over Go inputs, restrict signed inputs to the target's signed range, list lengths to the maximum Go int and blank fields to their zero values. Lean permits additional values. Defined scalar types use their underlying representation. The list model forgets nil versus empty and backing storage identity.

## Nested records and partial calls

A nested field is another generated structure. Lean declarations follow dependency order. Assigning `s.Inner.N` rebuilds each enclosing record while preserving all other fields. Struct equality descends into comparable fields. A slice anywhere in a record rules out equality, and a conversion that changes nested struct tags remains unsupported.

Unsigned complement and variable shifts are available in auto record graphs. A possibly negative shift count introduces a `Vergo.Outcome` result in the function and its callers. Match `.done` or `.panic` explicitly in the contract. The [standard-library examples](stdlib-records.md) also document the narrow zone-identity and error abstractions.

## Supported boundary

This section describes value methods. See [read-only pointer methods](modules.md#read-only-pointer-methods) for the separate snapshot model.

- Named and anonymous structs, including nested value structs, can have zero or more fields of the supported types. Literals, zero values, projections, local field assignments, swaps, comparable struct equality, direct calls and tuple returns use the same IR. Each assignment builds a fresh value, so earlier copies and other branches retain their old fields.
- Use concrete, non-generic struct value receivers and acyclic control flow. Pointer receivers, escaping addresses, dynamic method dispatch, bound method values, recursion and loops are outside this interface.
- A slice field can be passed through, replaced or measured with `len`. Indexed access and mutation of its backing array are outside the direct result interface. Existing operator restrictions still apply.
- The historical `move` and `sequence` contracts retain their two-field `Pool` interface and natural-number bounds. Use `auto` for new records. The two historical Move IR hashes changed with the schema format. The [replay](../research/m3/README.md#method-and-limits) checks those hashes and the Milestone 4 Model digests separately while preserving the original pilot freeze.
