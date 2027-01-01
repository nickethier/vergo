# Bounded and guard-directed conformance
Historical, not current behavior.

Use a small input domain to examine exact boundaries in the [single-call workflow](../../native-conformance.md).
Run these commands in `testdata/module` with a trusted Vergo binary and an isolated environment. Both the target and optional Lean module execute code.

```sh
vergo conform -target take -domain verify/TakeDomain.json -samples 3
vergo conform -target take -domain verify/TakeDomain.json -samples 64 \
  -admit verify/TakeAdmission.lean --json
```

The [example domain](../../../testdata/module/verify/TakeDomain.json) contains 64 pairs of integers in [0, 7]. Its declared equality guard prioritizes requests of 4, 3 and 5. The first command visits just those three boundary cases. The second command attempts all 64 pairs and admits the seven positive requests that exactly deplete the available quota. Among those seven, one satisfies the equality guard and none satisfies the implementation's rejection test.

## Domain file

Supply a JSON object with a `bounds` map keyed by every flattened input path. Use canonical decimal strings for inclusive `min` and `max`, or the strings `"false"` and `"true"` for booleans. Bounds must fit the selected target width. File paths are relative to the module root.

An optional `guards` array prioritizes boundaries described by the contract author. Each guard has a `left` input path, an `op` (`==`, `!=`, `<`, `<=`, `>` or `>=`) and a `right` constant string or input path of the same type. Boolean guards support equality and inequality. Guards do not discard inputs.

Vergo also recognizes an unconditional comparison at the root IR entry between input leaves or an input and a constant. It skips branches with prior checks or receiver writes, nested conditions and computed operands. Each recognized guard contributes equality and adjacent candidates within bounds. For two leaves, the generator starts at the lowest overlapping value where possible. Other inputs start at their minima. Remaining combinations follow lexicographic order in plan coordinates, skipping duplicates.

## Interpreting results

- `-samples` limits distinct candidate attempts per platform in this mode. The seed has no effect on enumeration. `domain.size` is the exact Cartesian product before filtering. `domain.truncated` indicates that the limit cut it short. A pass with truncation applies only to attempted and admitted inputs.
- `requested` counts admitted cases that both runners must compare. If admission rejects every candidate, the run is incomplete. Discards appear under `discarded.admission`.
- `domain.subset` compares the admitted set to all representable input combinations. `domain.guards` counts true and false evaluations on admitted cases. These are input predicate counts, separate from execution completion and formal proof coverage.
- The optional [Lean example](../../../testdata/module/verify/TakeAdmission.lean) defines `admit : List String → Bool` over ordered input leaves and proves that every accepted row decodes to a pair satisfying the restricted precondition. The report records its source digest. The theorem covers this predicate only. Vergo neither infers a sampler from arbitrary Lean propositions nor claims that this predicate captures the full contract.

## Check a bounded domain against a specification

Use the [independent quota specification](conformance-specs.md) to check
every admitted pair in the example domain. From `testdata/module`, run

```sh
vergo conform -target take -domain verify/TakeDomain.json -oracle verify/TakeOracle.lean -samples 64 --json
```

The oracle supplies both admission and observation checks. Passing a
second predicate with `-admit` is an error. Guard counts use the admitted
cases. Here all 64 pairs qualify, including requests that exceed the balance.
