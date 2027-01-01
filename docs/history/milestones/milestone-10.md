# Milestone 10 — Named slices and ordered writes
Historical, not current behavior.

**Plan** · [Roadmap](../../roadmap.md) · [M9 results](milestone-9-results.md) · [Native controls](../../../research/m10/baseline.py)

Can Vergo prove that swapping two page IDs leaves every other ID alone, even when both indices name the same element? What does the caller see if the second index is invalid?

Use the three [Pgids methods](https://github.com/nickethier/bbolt/blob/c33682e3617ffeebc908dbb135c05e7168a14f34/internal/common/page.go#L343-L347) that bbolt passes to Go's sorter in [freelist enumeration](https://github.com/nickethier/bbolt/blob/c33682e3617ffeebc908dbb135c05e7168a14f34/internal/freelist/hashmap.go#L131) and [reload](https://github.com/nickethier/bbolt/blob/c33682e3617ffeebc908dbb135c05e7168a14f34/internal/freelist/shared.go#L272). These small methods combine defined slice and element types, signed indexing, unsigned ordering and mutation through a copied slice header. Proving the three concrete methods leaves interface dispatch, sort.Sort and both callers outside the claim.

## Baseline and exit targets

Pin [Vergo e897124](https://github.com/nickethier/vergo/tree/e8971248d16a89a32efce3f47162bc0f340d249d) and [bbolt c33682e](https://github.com/nickethier/bbolt/tree/c33682e3617ffeebc908dbb135c05e7168a14f34). Go 1.26.12 scans on linux/amd64 and linux/386 each loaded 14 packages with 54 candidates and 507 blocked declarations. All four Pgids methods first fail with `expected struct receiver`. The [loader](../../../internal/core/load.go) also rejects direct slice stores outside loops.

| Stage | Property required on each architecture | Targets | Checks |
|---|---|---:|---:|
| Preserve M9 | Freeze all existing selectors and model hashes | 54 | 108 |
| Pgids.Len | Exact visible length, including nil and non-nil empty slices | 55 | 110 |
| Pgids.Less | Strict unsigned comparison of the original elements, no writes | 56 | 112 |
| Pgids.Swap | Exact transposition of the original values, unchanged length and all other elements | 57 | 114 |

Quantify over representable slice lengths and all target-width int indices. For both indexed methods prove a bounds panic exactly when either index is negative or at least the length. For Swap also establish that no write precedes that panic. Distinguish panic from rejection, timeout and missing evidence.

## Implementation order

1. **Make receiver support a type rule.** Share eligibility between [discovery](../../../internal/core/discover.go) and lowering. Admit non-generic, package-declared value receivers whose underlying slice element has underlying type uint64. Resolve aliases while retaining the named method identity, package and element width. Reuse the existing slice input representation after Go type checking. A copied header still refers to the caller's backing array. Require stable reads and exclusive access during writes. Do not apply the non-nil struct-pointer assumption.
2. **Prove reads first.** Extend [interface selection](../../../internal/core/interface.go), automatic contract authoring and rendering for acyclic length and indexed comparisons. Check signed bounds before conversion to natural indices. Compare IDs as unsigned 64-bit values on both widths. Freeze contracts before proving them. Use a second package with unrelated names and equivalent free functions to rule out selector-specific behavior.
3. **Generalize direct stores.** Admit straight-line updates to one leading slice with int indices. Reuse [memory versions](../early/mutation.md) and synthetic post-state results without inventing a loop slot. Capture both right-hand values before either store in a parallel assignment. A later load in a separate statement must see the new memory. Lower actual SSA instructions, with no swap recognizer. Keep store order and bounds checks observable in serialized IR, evaluation, executable Lean and the independent quotation.
4. **Close the panic gap.** A panic tag alone cannot establish unchanged memory. For this first subset, require checked evidence that every possibly failing access is guarded before the first write. Validate that subsequent accesses use already checked indices on the same unchanged slice extent. Reject a potentially failing fresh index after a store with a source diagnostic. Avoid a general partial-memory-on-panic model until needed. Demonstrate that corrupting this ordering fails validation or proof.
5. **Compose the checked methods.** For valid indices prove that swapping twice restores the entire slice, that Len is unchanged and that Less after Swap observes the reverse comparison on the original slice. Include ties and self-swaps. Bind the actual checked models to fresh receipts using [composition replay](../../../research/m8/compose.py). Count these theorems separately. The pointwise Swap contract remains mandatory since a no-op is also an involution.

Keep Pgids.Merge blocked on slice returns, allocation and aliases. Keep Pages methods blocked on pointer elements. Reject escaping element addresses, additional mutable slices, reslicing, append, unsafe operations and unsupported element widths in the new path. Leave existing slice profiles intact. Defer Meta.Copy and BucketStats.Add to separate work on pointer aliases and conditional record updates.

## Native controls and proof challenges

Run `python3 -B research/m10/baseline.py ../bbolt` with Go 1.26.12 and both Linux widths executable. The [fixture](../../../research/m10/pgids_test.go.txt) checks backing-array sentinels, duplicate values, extreme int indices and the high bit of Pgid. The original and temporary-variable rewrite passed on amd64 and emulated 386. Each of the five other edits failed at its expected native check on both widths.

| Edit | Required distinction |
|---|---|
| Return capacity | An empty interior view can have spare capacity |
| Compare as int64 | Zero precedes 2^63 |
| Use less than or equal | Equal IDs never compare less |
| Replace parallel assignment with sequential copies | The second load sees the overwritten first element |
| Zero the first element before loading the second | A valid first index and invalid second index expose a partial write |
| Save the first value in a temporary | Equivalent behavior including bounds failures |

Reuse the [challenge harness](../../../research/bbolt_challenges.py). For supported behavioral mutations require stale evidence, successful translation agreement and failure of the frozen property. For unsupported operations such as an unguarded late access require an explicit blocker. Verify the equivalent rewrite afresh. Compare native, IR and both Lean paths on the same inputs. Corrupt one translation's memory version, then both. Require agreement to catch the first and native comparison to catch the shared mistake.

## Release gate

- Replay the [M9 benchmark](../research/m9/README.md) on its pinned checkout, including earlier regressions, compositions and mutation controls. Keep its fixed manifest separate from the expanded fork. Compare all 108 existing Model hashes and investigate drift. Regenerate receipts with the candidate executable.
- On the expanded fork run both scans, native internal/common tests and vet, then verify and status. Match all 57 selectors by package and platform with 114 fresh proofs and validated translations. Report extra candidates separately. Change no production bbolt Go or dependency files.
- Run an uninterrupted [verification suite](../../../scripts/verify.sh) with Lean 4.22.0. Retain all four self-checks, 44 standard-library targets, signed matrix, 64 frozen models and 24 historical sessions with edits. Publish replay commands, time, peak memory, trusted assumptions and outstanding blockers.
