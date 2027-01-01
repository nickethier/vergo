# D · Loop verification pilot
Historical, not current behavior.

**Decision.** Start with inductive loop-header transitions and one invariant per header. Offer recursive equations when a downstream proof consumes them or an executable model is useful. Both forms closed K3 and K4 at the handwritten model level. The same invariant and decreasing measure did the work in both. A full CFG, instruction-level interpreter or actual generated model could change this decision.

## Evidence

Run `python3 replay.py` here with Go 1.26.12 and Lean 4.22.0 on PATH. Only standard libraries are needed. The script generates isolated temporary variants, runs the native controls and Lean checks and replaces raw.json and results.csv with new measurements. The contract digest in the CSV covers the entire Loops.lean including its propositions. See raw.json for source digests, versions and output. Costs and tokens were unavailable.

| Arm | K3 theorem lines | K4 theorem lines | Combined elapsed ms |
|---|---:|---:|---:|
| Direct header relation | 11 | 15 | 1255 |
| Recursive equations | 11 | 16 | 1168 |
| Both with agreement and safety wrappers | — | — | 1719 |
| Both after systematic renames | — | — | 1785 |

One trial per arm including process startup and elaboration. The isolated arms keep both definitions, shared lemmas and the same contracts. They omit the final agreement and input wrappers. The differences are too small to select a winner. Agreement took 4 additional lines for K3 and 5 for K4. A single edit round repaired a reserved Lean identifier and moved l,h into explicit theorem binders so recursive applications could change them. The wrappers then checked on the first attempt. No proof edits were needed for alpha-renaming.

### What Lean checked

- **K3.** Sum8.direct constructs a finite path to the natural prefix sum modulo 256. Sum8.recursive proves the same value from recursive execution. Sum8.agree determines the result of any path. The header invariant is acc = pre(i) mod 256 and i ≤ n. Obligations are zero initialization, step preservation via Nat.mod_add_mod, exit at i=n, and decrease of n−i. Sum8.uint8 proves the target result and that every guarded increment fits 8 bits. Natural modulo models the wrapping add.
- **K4.** Lower.lowerBound connects sorted UInt64 arrays and a key to a finite Runs derivation, an in-bounds return and both partition inequalities. Lower.agree forces every derivation to return the recursive result. Membership uses a total lookup with default zero. Lower.allSafe separately checks that every midpoint accessed on the path is in range, independently of sortedness. For length below 2^63, Lower.safe proves representable subtraction and midpoint increment and strict decrease of h−l on either edge. Lean's omega discharges these linear bounds including division by two. The one initial invariant, two preservation cases and exit proof are common to both approaches. Only preservation uses monotonicity of the predicate.
- Axiom reports for the entry theorems show propext and Quot.sound, plus Classical.choice for K4. The models assume mathematical nonnegative indices, a stable array, and the stated amd64 bound. The agents have hand-normalized the two Go functions into Lean. There is no proof linking the generated machine code or source to these definitions, nor a proof that a signed Go operation implements each natural operation.

### Native controls

The Go tests finished in 270 ms including compilation and startup. Original and rewritten loops matched independent oracles on all 256 byte inputs and 2,475 sorted array/key pairs (length 0–8, values 0–3, keys 0–4). Changes included moving the increment into the body and replacing the loop guard with an explicit break. Lean renames were checked separately. Automatic proof reuse across Go rewrites remains untested.

| Deliberate defect | Witness |
|---|---|
| Drop final add | 254 mismatches. At n=24 expected 20 and got 253 |
| Use ≤ instead of < | [1,3,3,9], key 3 returned 3 instead of 1 |
| Remove +1 | [1], key 2 repeats the exact header (0,1). A temporary observer stopped on the unchanged state |

**Reopening trigger.** Compare a generated SSA header with these equations after actual Go rewrites. Revisit the recommendation if recursive equations can reuse stable proofs where block-level proofs repeatedly break, or if the agreement bridge fails to scale. Start with generated K3 and the dropped-add witness.
