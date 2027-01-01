# E · Isolated mutation and caller-visible effects
Historical, not current behavior.

**Decision.** Keep the public pilot read-only. Prototype a checked rule for fresh, local, elementwise construction as the first extension. Reject other stores and unknown calls until their effects are justified. None of these tests proves the rule or establishes its coverage in real repositories.

**Prediction.** A fresh local destination with a single store per element and return-only escape can be treated as a value. Disjoint current slice lengths cannot justify erasing a discarded append. Comparing only return values will miss some bugs.

## Observations

The recognizer in guard.go uses Go type and binding identity to check a specific allocation, range, store and return pattern. It restricts the operation to doubling uint64 elements. It accepts alpha-renaming. A separate native oracle checks the cases against contract.md. It also mutates returned elements and checks all original backing cells.

| K5 candidate | Decision | Violations in 72 cases | Assessment |
|---|---|---:|---|
| Twice | Lift | 0 | Expected |
| Renamed | Lift | 0 | Expected |
| Leaks | Reject helper call | 72 | Global reference exposes the result |
| Reuses | Reject missing make | 57 | Nil, spare capacity or aliased writes |
| WrongDest | Reject input store | 36 | Mutates input on nonempty views |
| Discards | Reject helper call | 0 | Unnecessary rejection. The helper does nothing |

The six shapes gave two valid acceptances under test, three justified rejections, one unnecessary rejection and no observed unsound acceptance. With input [1], Reuses and WrongDest both overwrite the input with 2. Leaks stores even an empty non-nil result in the global. Each run covers all 70 non-nil full-slice expressions on lengths 0–4, nil, and a singleton maximum uint64.

**K6.** An array of cells plus pointer indices matched 90 cases. Treating the second read as independent failed on all 30 same-cell cases. Start both inputs at 10 and observe 11 for the shared cell versus 10 for distinct cells. Each pair of indices on lengths 1–4 was exercised with uniform words 0, 10 and maximum uint64. This observation concerns the read alone. Eliminating the increment would also lose a caller-visible effect.

**K7.** The model in main.go represents a slice by allocation ID, offset, length and capacity. It writes to the caller's next cell when spare capacity exists. The fresh allocation in the other branch becomes unreachable, so the model skips its construction. Against Go, the model matched return or panic presence and all caller-visible cells in 3,699 cases, including 1,741 panics.

| Condition | Cases | Consequence of dropping the write |
|---|---:|---|
| Length equals capacity | 1,776 | No observed difference |
| Spare capacity, different return | 140 | Caller sees wrong return and memory |
| Spare capacity, identical normal return | 894 | Return-only comparison misses the bug |
| Spare capacity, panic after write | 889 | Memory still differs after recovery |

For the subset with a shared allocation, disjoint logical element ranges and nonempty b, dropping append failed in 358 of 603 cases. This includes empty a. The smallest example uses x=[1], a=x[:0], b=x. The native return is 9. With both views nonempty, set x=[1,2] and b=x[1:]. Using a=x[:1:1] returns 2, while a=x[:1:2] returns 9. Only capacity changes.

K7 loops over n=0–4. For each n, a is nil or any legal full-slice view of allocation 1. The second argument is nil or any view of allocation 1 or 2, both of length n. Distinct initial values 1–4 and 5–8 ensure every write of 9 is visible. The count includes repeated nil combinations across sizes. Distinct allocations of unequal sizes, all possible words, panic identity, allocation failure and concurrency were outside the enumeration. The literal 9 deliberately differs from every initial cell. A preexisting 9 could hide a write in a value-only comparison.

## Proposed effects and next decision

| Entry | Reads | Writes and aliases | Exceptional behavior |
|---|---|---|---|
| Twice | xs elements | Fresh range [0,len), exposed only by return, no caller writes | Prove index safety |
| Touch | a before increment, b afterward | Cell a, may equal b | Require both non-nil |
| AppendRead | b[0] after append | If len < cap, write allocation(a)[offset+len] | If b empty, panic with updated heap |

The next proof obligation is that fresh output construction preserves every pre-existing cell and produces a non-nil, length-preserving sequence of doubled words. Emit the allocation identity, typed uses and loop index relation as evidence for a Lean checker. If calls account for many rejections on a real corpus, add checked no-write and no-escape helper summaries before general heap support. If a required target modifies caller-owned data, revisit explicit state with committed mutations on both normal and panic paths. No proof, axiom audit or verified correspondence was attempted here.

## Replay

From this directory with Go 1.26.12 on PATH, run `sh replay.sh` and compare stdout to observed.txt. Run `GOWORK=off go vet ./...` for the static check. Both completed successfully on linux/amd64. Hashes are in manifest.txt. All rows in results.csv share the same invocation. Rejections are properties of the fixture recognizer. The model is handwritten Go, with possible correlated errors in assumptions and oracle.
