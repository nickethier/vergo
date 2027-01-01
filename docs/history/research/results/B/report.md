# B · Go frontend decision
Historical, not current behavior.

**Use public SSA with a typed-source side table.** The hypothesis was that public SSA preserves branch order and loop state while typed syntax supplies better source ranges. All eight fixture families loaded through go/packages and x/tools/go/ssa on both targets. An independent consumer of the serialized amd64 subset agreed with native Go and the mathematical oracles on 3,536 cases. These are tests. This track establishes no Lean theorem or source equivalence.

## Measured evidence

| Case | Typed expressions | Blocks | Instructions | Phi | No position | Candidate checks | Native comparisons |
|---|---:|---:|---:|---:|---:|---:|---:|
| K1 Fits | 9 | 3 | 7 | 1 | 2 | 0 | 216 |
| K2 Quot | 3 | 1 | 2 | 0 | 0 | 1 | — |
| K3 Sum8 | 13 | 4 | 9 | 2 | 3 | 0 | 256 |
| K4 LowerBound | 30 | 6 | 17 | 2 | 5 | 3 | 2,772 |
| K5 Twice | 18 | 4 | 15 | 1 | 8 | 4 | — |
| K6 Touch | 5 | 1 | 5 | 0 | 0 | 2 | — |
| K7 AppendRead | 7 | 1 | 8 | 0 | 3 | 4 | — |
| K8 Move | 31 | 4 | 26 | 0 | 3 | 6 | — |
| Guard | 9 | 3 | 7 | 1 | 2 | 1 | 36 |
| Swap | 10 | 4 | 9 | 3 | 3 | 0 | 256 |

- The K1–K8 representatives contain 89 instructions including six synthetic phi operations. 24 instructions lack a token position, including control transfers and temporaries. Even positioned instructions only give a point. TypedSource records start and end for typed expressions. There is no unique automatic correspondence for arbitrary synthetic operations. Preserve block provenance alongside AST ranges.
- The check counter conservatively flags division, pointer reads, indexed addresses, make-slice and append. It counts 20 sites on K1–K8, including provably safe uses. K4's divisor 2 is safe and its element pointer comes from indexing. The remaining important check is the index bound. These are candidate sites, neither an exact panic count nor a complete safety analysis.
- Target type sizes gave 64 and 32 bits for int. Structural counts matched despite this semantic difference. Store the target explicitly in future artifacts. Only amd64 was executed. Two independent extractions of identical sources produced zero differences across all 12 emitted JSON files. This does not guarantee stability after edits or a tool upgrade.
- The dedicated channel receive rejection probe yielded one unsupported operation per target at probes.go:13:39 and emitted no JSON. The extractor is diagnostic and only rejects that probe explicitly. Its other outputs do not certify backend support. Production needs a positive allowlist over the complete reachable graph.

## Discriminating cases

**Short circuit.** Guard(7,0) would panic if the division were eagerly evaluated. In Guard.json the false edge bypasses the division and passes false directly to the join. Every tested zero-divisor case returned false. Fits.json follows the same structure. The first edge of If is the true edge.

**Simultaneous phi updates.** Swap.json passes [t2,t1,t0] into parameters [t1,t2,t3]. The interpreter snapshots the incoming values before binding. A sequential-update mutant returned (3,3) for Swap(2,3,1), while native Go and the snapshot implementation returned (3,2). Keep this regression in the semantics suite.

**Compiler comparison.** At the compiler's build pass Fits has three blocks like public SSA, plus explicit memory and result plumbing. AppendRead expands from one public block to nine compiler blocks exposing capacity, stack storage, runtime.growslice, the memory chain, bounds branch and PanicBounds. Public SSA retains an append call even though its result is discarded, but creates four instructions to materialize the variadic argument. Dropping the unused call would lose a caller-visible effect. Preserve it and require explicit heap semantics or rejection. Compiler dumps are read-only comparison data.

## Reproduction and scope

From this directory run `sha256sum -c SHA256SUMS` then `bash replay.sh`. Tested with Go 1.26.12 linux/amd64, x/tools v0.50.0, Python 3.12.16, Bash and diff. The first run requires the module cache or network. The build uses -buildvcs=false because the initial default build could not collect VCS status here. The script copies the fixtures, runs two fresh extractions, compares their complete diagnostics, executes check.py against generated JSON, replays the same vectors through native Go and compares recorded evidence. Use --record only to intentionally refresh evidence. The 1,208 ms warm wall time in results.csv is shared across the batch. The contract digest is the plan containing the prose contracts.

K1 uses all triples over {0,1,2,90,100,2^64−1}. K3 covers every byte. K4 uses sorted tuples of lengths 0–5 over the same six values and all six keys, with Python bisect_left as reference. K4 arithmetic only covers nonnegative representable intermediates. The Python interpreter handles the tested subset with a 1,024-block limit and raises on exhaustion. Memory, general panic handling, unsupported calls, arbitrary identifiers and source-to-IR soundness remain outside its scope. A clean replay should regenerate all outputs before trusting any checked property.

**Next decision.** Use SSA edge arguments for scalar code and record source loop headers for invariant placement. Revisit structured lowering if track D shows an avoidable proof burden from reconstructed loops. Reopen the compiler-hook question only with an observable discrepancy that cannot be repaired using the language specification, typed syntax and SSA.
