# Logical obligations and condition generation
Historical, not current behavior.

This design specifies L1 and L2 under the [L0 contracts](logical-contracts.md). The [pilot translation](../../../internal/proofbench/logic/lower.go) supplies examples. Its JSON messages and benchmark digests stay private to the experiment.

## L1 expression validation

An obligation means that for every assignment to the ordered inputs, if all assumptions hold then the conclusion holds. An empty assumption list means true. Both assumptions and conclusion reference Boolean nodes. Every input is universally quantified, including unused inputs.

Validate every node before exposing an immutable graph. Number nodes and inputs from zero. Require exact arity, earlier child indices, in-range input indices, valid literals and an exact match between declared and inferred result sorts. In this table T is any one sort and W is either BV8 or BV64. Repeated letters require equal sorts.

| Opcode | Operands | Result | Meaning |
|---|---|---|---|
| 1 arg | input index | declared input sort | Positional binding |
| 2 const | literal | literal sort | Exact value |
| 3 add, 4 sub | W, W | W | Arithmetic modulo two raised to the word's bit width |
| 5 lt, 6 le | W, W | Bool | Unsigned comparison |
| 7 eq | T, T | Bool | Value equality |
| 8 not | Bool | Bool | Negation |
| 9 ite | Bool, T, T | T | Choose second operand when true, third otherwise |

Reject unknown versions, tags, unbound roots, malformed lengths and trailing bytes. Bound allocation, traversal and inlining before expansion. Budget exhaustion leaves verification unresolved.

## Canonical bytes

Traverse assumptions in order followed by the conclusion. Visit operands left to right, emitting each structurally distinct node once in postorder. Intern by opcode, sort and exact payload including canonical child indices. Memoize visited nodes to preserve sharing. Exclude unreachable nodes after validation. Reject noncanonical serialized input by comparing with re-encoded bytes. Preserve operand and assumption order. Logical simplification requires separate justification.

Use unsigned big-endian integers. Counts, indices and versions are four bytes. Each list starts with its count. Concatenate these fields without padding.

1. ASCII `vergo.obligation` and one zero byte.
2. Logic version 1, semantics version 1 and one byte for target width (32 or 64).
3. Input sort list. Sort codes are one byte each, Bool = 1, BV8 = 2, BV64 = 3.
4. Node list. Each node has a one-byte opcode, one-byte result sort and payload. Encode arg as an input index, const as one byte for Bool (0 or 1) or BV8 and eight bytes for BV64. Other payloads contain exactly the child indices specified above.
5. Assumption index list, conclusion index and list of distinct dependency IDs sorted by raw bytes.

ObligationID is SHA-256 of these bytes. Encode each dependency as 32 raw bytes. Compute dependencies first. Reject mismatched IDs, cycles, missing checks and conflicting contents under one ID. Bind provenance to the current plan separately. Change the logic version for encoding or logical meaning changes and the semantics version for changes to Go interpretation.

## L2 generation

Rebuild and validate the selected [semantic program](../../../internal/core) from current sources. Admit only total, pure, acyclic, single-result scalar functions and Boolean rules in this fragment. Check discarded computations too. Reject unknowns, erased behavior, unsupported effects, possible panics and incomplete paths. Inline calls by substituting typed arguments. Translate greater comparisons by reversing operands. Lower both sides of every branch into ite. Carry reviewed explicit preconditions as ordered assumptions and record their origin. Without an explicit contract start with no assumptions.

A dependency edge requires independent discharge. Inlining grants no callee assumptions. For a reviewed callee precondition P and argument expression a, generate a separate Boolean conclusion P(a) under the caller assumptions and the path condition at each call site. For example, two calls on opposite sides of a branch require two checks, one assuming the test and the other its negation. Never assume P(a) in its own proof. Record the call site and path in provenance even when identical obligations share an ID. Require the callee contract proof as a dependency before using any modular summary. Until that composition is justified, inline or report unsupported. Regenerate all required roots from the selected rules before checking plan completeness.

### Using a scalar plan

[condition.Generate](../../../internal/condition/plan.go) takes the directory, rule filter, reviewed clauses and package patterns. It uses the current Go build context and rejects the entire selection on discovery errors, unsupported rules or an empty result. Keep the selection and contracts under reviewer control. Pass them independently to `Plan.Validate` to regenerate the plan. Supplying a smaller selection changes the question.

- Each `Requires` names a package-qualified function, a unique clause label for that function and an unconditional, dependency-free [logic obligation](../../../internal/logic/README.md) whose conclusion is the predicate. The width and all input sorts must match. Unused clauses fail generation. This interface takes already reviewed predicates. It does not parse Lean contracts.
- `Manifest` records each declaration, signature, digest of the validated semantic program including its callees and ordered premise labels. The plan retains the exact clauses. Validation compares the regenerated content and provenance, including locations. A source edit that preserves the semantic program and recorded metadata can preserve the plan. This binding does not replace production build evidence.
- `Roots` lists every selected rule occurrence. Follow each claim’s dependency IDs with `Lookup` to obtain the claims and all their origins. The [lowerer](../../../internal/condition/lower.go) inlines each call at its dominating check, even when the result is discarded. Uses of the result share the same expression. Nested callees inherit root assumptions and branch conditions. Each call clause becomes an independent dependency of the root. The implementation never consumes a callee summary.
- The plan uses L1 list limits, a shared 4 MiB budget for canonical claims, origins and reviewed clauses, and a separate 1,048,576-unit work budget for traversal, path bytes, predicate substitution and repeated canonicalization. Exhaustion returns `logic.ErrLimit` without a partial plan. These limits apply after Go extraction and core validation.

Run `go test ./internal/condition` for the [differential and rejection tests](../../../internal/condition/plan_test.go). The scalar suite compares against the existing core evaluator over every byte pair, both Boolean inputs and 121 pairs at 64-bit boundaries. Neither successful generation nor one checked root establishes the plan.

## Conformance examples

For [RuleOverflow](../../../internal/proofbench/testdata/scalar/scalar_test.go), use two BV8 inputs, empty assumptions and no dependencies. The nodes in order are `arg(0)`, `arg(1)`, `add(0,1)`, `le(0,2)`. The conclusion index is 3. On a 64-bit target the expected ID in hexadecimal is `8b77a30d70e0364f306fdfc521ed51b38938247fe6fae85b3abefa51adb9f913`. Inputs 1 and 255 produce zero after addition and falsify the rule.

RuleGuarded instead concludes `ite(lt(sub(255,x),y),true,le(x,add(x,y)))`. The guard remains in the expression. The pair (1, 255) takes the true branch. At the boundary (1, 254) satisfies the comparison. Test all byte pairs against compiled Go. Require stable IDs under source renaming and alternative graph construction orders, and different IDs when the guard, assumptions, target width or dependencies change.
