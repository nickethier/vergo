# Value structs and value methods
Historical, not current behavior.

Use `-profile auto` and select a declared method by its Go type and name. From the repository root, inspect the generated interface first.

```sh
go run ./cmd/vergo emit -profile auto -pkg ./examples/records -func State.Step
go run ./cmd/vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

[State.Step](../../../examples/records/state.go) calls `Policy.Allows` and updates a copy of the receiver. The [contract](../../../examples/records/Step.lean) specifies both branches. A rejected request returns the original state, including its counter. On acceptance the remaining quota drops by exactly the cost, the counter increments modulo the target word size and the frozen flag stays unchanged. The [proof](../../../examples/records/StepProof.lean) splits on the two flags and the cost bounds. Changing the policy's inclusive limit to an exclusive one breaks the proof.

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
| string | List (BitVec 8) |
| [N]uint8 | Vector (BitVec 8) N |
| []uint64 | List (BitVec 64) |

When writing a contract over Go inputs, restrict signed inputs to the target's signed range, list lengths to the maximum Go int and blank fields to their zero values. Lean permits additional values. Defined scalar types use their underlying representation. The list model forgets nil versus empty and backing storage identity.

## Nested records and partial calls

A nested field is another generated structure. Lean declarations follow dependency order. Assigning `s.Inner.N` rebuilds each enclosing record while preserving all other fields. Struct equality descends into comparable fields. Strings and arrays are compared by content. A slice anywhere in a record rules out equality, and a conversion that changes nested struct tags remains unsupported.

Unsigned complement and variable shifts are available in auto record graphs. A possibly negative shift count introduces a `Vergo.Outcome` result in the function and its callers. Match `.done` or `.panic` explicitly in the contract. The [standard-library examples](../early/stdlib-records.md) also document the narrow zone-identity and error abstractions.

## Supported boundary

A method's receiver may have fields of unsupported types while no reachable code uses them. So may the structs that a function takes by value or keeps in a variable. The fields are [left out of the structure and reported](../../modules.md#fields-without-a-model). Every other struct needs a model for all of its fields.

This section describes value methods. See [read-only](../../modules.md#read-only-pointer-methods) and [writable](../../modules.md#writable-pointer-methods) pointer methods for the separate snapshot model, which allows loops. A function can also [call pointer methods on a struct in its own variable](../../modules.md#pointer-methods-on-a-local-struct).

- Named and anonymous structs, including nested value structs, can have zero or more fields of the supported types. Literals, zero values, projections, local field assignments, swaps, comparable struct equality, direct calls and tuple returns use the same IR. Each assignment builds a fresh value, so earlier copies and other branches retain their old fields.
- Use concrete, non-generic struct value receivers and acyclic control flow. Pointer receivers, escaping addresses, dynamic method dispatch, bound method values, recursion and loops are outside this interface.
- Arrays and slices can hold any integer type. A slice field can be passed through, replaced, indexed or measured with `len`. `cap` is rejected. A function that compares a slice with nil works [only in rules](../../modules.md#nil-and-empty). A pointer method can also [write its elements](../milestones/milestone-95.md). An element of an array field can be read and written, which changes only the copy. Existing operator restrictions still apply.
- The historical `move` and `sequence` contracts retain their two-field `Pool` interface and natural-number bounds. Use `auto` for new records. The two historical Move IR hashes changed with the schema format. The [replay](../research/m3/README.md#method-and-limits) checks those hashes and the Milestone 4 Model digests separately while preserving the original pilot freeze.

## Mutable record references

Use `-profile auto` for a function whose first arguments are pointers to the same nonzero-sized named record. Its fields can be machine integers, booleans and nested named value records. Remaining arguments and ordinary results are scalars. A pointer receiver counts as a root when a method takes additional pointer arguments. A method with only a receiver pointer keeps its existing [receiver contract](../../modules.md#read-only-pointer-methods).

The model takes one target-width identity per pointer, followed by one initial record per pointer, then the scalar arguments. Zero denotes nil. Matching nonzero identities name a single live cell initialized by the **first** matching record. For example, with identities `7 0 7 9` and records `a b c d`, writing through the third pointer changes the first and third projections. The second projection keeps the nil placeholder `b`. The unused initial value `c` has no effect. Return values precede the final snapshots in pointer order.

Loads freeze their value when the instruction executes. Copying a local link copies the reference to its cell. Subsequent writes through the link remain visible through every alias. Direct stores and straight-line writer helpers preserve completed writes when a later dereference panics. See the [pair contract](../../../testdata/conformance/m16_memory/verify/Late.lean) and [third-root alias contract](../../../testdata/conformance/m36_pointers/verify/Fault.lean). Earlier panic-only models with no preceding write retain their output shape. A loop with one natural header carries the live cells across transitions and takes explicit fuel.

The compiler specializes each possible identity partition into the existing typed value IR. Historical pair, map and triple formats retain their wire tags and receipts. The general record schema uses version 44, with the number of roots inferred from the leading identity inputs and recorded under `memory_roots`. Validation checks the ordered partition tests, active cells, alias projections, loop slots and nil placeholders. The same target-dependent IDs flow through the existing evaluator and both Lean translations. The agreement theorem does not prove the Go frontend's choice of cells or addresses. Native differential tests check that choice separately.

Partition count grows quickly. Two, three and four roots give five, fifteen and fifty-two cases. Existing IR depth and work limits bound extraction. Escaping addresses, pointer arithmetic, heterogeneous root types, caller records containing pointers, loop-carried pointer identities, allocation across loop iterations and arbitrary heap graphs remain outside the model. Fresh cells require successful allocation and callers must exclude concurrent access.
