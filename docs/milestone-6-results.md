# Milestone 6 results

[Experiment plan](milestone-6.md) · [Module guide](modules.md) · [Trust boundary](consolidation.md)

The standalone signed predicate that blocked the self-verification experiment now works as a free function, a value method and a cross-package call. A tuple fixture adds an unrelated unsigned helper. All four properties hold on linux/386 and linux/amd64. The existing four-count production check still includes its separate failure count.

## What changed

The [planner](../internal/core/plan.go) resolves each validated graph before Lean emission. It records Go domains, Lean representations, result adapters and possible effects. It checks callee arguments and results, propagates effects and rejects a new direct interface that could hide a panic, rejected input or exhausted loop. The CLI uses this data for authoring and evidence, replacing signature parsing. Existing proof-facing adapters still handle padding, naming, machine state and the historical Nat, Int, BitVec and outcome choices. Incompatible representations such as a Nat caller passing uint64 to a BitVec 64 tuple helper fail at the call site.

The new acyclic path covers signed comparisons and value-preserving conversions between int, int32 (rune) and int64. Width, sign and bounds survive into [verification evidence](modules.md#signed-inputs-and-rendering-evidence). Unsupported narrowing, fixed-width signed loop slots and general signed arithmetic remain blocked. A review also found a pre-existing hazard in mixed signed division. With x = MinInt, Go evaluates x / −1 to MinInt. Unbounded Lean Int division produces a positive number. Vergo now rejects potentially overflowing division on the affected path. The existing checked quotient adapter has a separate range guard.

**Deferred stretch target.** On both widths [signedBounds](../internal/core/eval.go) now passes the int64 result check and stops at the conversion from uint64 to int64. Its variable shift, subtraction and negation require a precise treatment of overflow and negative shift counts. Restricting a theorem to two inputs would leave the other translated executions unchecked.

## Verification and challenge results

| Property | Positive test | Deliberate error and witness |
|---|---|---|
| [Matrix acceptance](../testdata/signed) | 8/8 platform checks. Moving a comparison into another package preserved the proof. Editing the input invalidated saved evidence. | Admitting zero changed the result at all-zero counts. Agreement still passed on the new program and the old contract failed. |
| [UTF-8 scalar](../examples/unicode/ValidRune.lean) and [UTF-16 surrogate](../examples/unicode/IsSurrogate.lean) | Both installed functions and equivalent rewrites proved on both widths against a [shared specification](../internal/contracts/UnicodeScalar.lean) for every Lean Int. | Admitting U+D800 as a scalar or excluding it from surrogates failed the corresponding proof on both widths. |
| Isopleth inRange | Inclusive lower bound and signed 32-bit upper bound | Excluding the maximum failed at (2147483647, 1). |
| Isopleth validExponent | Exactly the signed 32-bit interval over int64 | Dropping the lower bound failed at −2147483649. |
| Isopleth IsNameRune | ASCII letters and underscore at any index, digits and hyphen only after index zero | Allowing index zero failed at ('-', 0). |

The [signed oracle](../internal/core/signed_differential_test.go) compared 204 observations per width across eight functions. The [Unicode experiment](../cmd/vergo/unicode_test.go) compared 68 inputs × two functions × three versions × two widths. Native Go, the Go IR evaluator, executable Lean and interpreted quoted Lean agreed. The samples include extrema, boundary neighbors and deterministic random values.

One-sided changes to widening, comparison and branch guards broke Lean agreement. **Changing the guard on both sides preserved agreement.** The native witness detected the wrong result. Extraction, shared control flow and interpretation remain trusted. The tests exercise this boundary and the proofs concern the generated models. No compiler-correctness or binary-equivalence theorem follows.

In disposable Isopleth copies, the three new properties passed 6/6 on the originals and 6/6 after equivalent rewrites. All six regressions failed in the proof stage. The Go tests included boundaries and 4,096 deterministic samples per predicate on each width. A clean application of the combined pilot patch passed 14/14 checks in 68.12 seconds with 583 MiB peak RSS. The focused IR tests, vet and CLI build passed. The full Isopleth Go suite was outside this rerun. The [earlier gzip fixture mismatch](milestone-5-results.md) remains separate. Isopleth source, patches and receipts stay outside this repository.

## Coverage

Counts below are per width. Both architectures gave the same candidate sets and retained every baseline candidate. A candidate has passed extraction and rendering. Only a successful contract check counts as a proof.

| Pinned sources | Before | After | Change |
|---|---:|---:|---|
| Vergo 16033a1 | 19/314 | 19/314 | 17 examples and two production functions |
| Isopleth 62e2501 | 5/946 | 11/946 | Three new proofs and three additional candidates |
| unicode/utf8 and unicode/utf16 | 0/28 | 4/28 | Two proofs and two RuneLen candidates |

Vergo with the new implementation has 19/338 candidates. The other new Isopleth candidates are assemble.covers, providerfixture.active and wml.closes. These three and both RuneLen functions are unproved.

## Reproduction and cost

Use Go 1.26.12 and Lean 4.22.0. This run used Linux amd64 and emulated Linux 386. Make both target binaries executable through the host or Go execution wrappers. From the repository root run

```sh
sh scripts/verify.sh
go build -o ./vergo ./cmd/vergo
python -B research/m6/compare.py ./vergo
python -B research/m3/replay.py
(cd testdata/signed && ../../vergo verify)
```

The [baseline hashes](../research/m6/models.sha256) cover 42 standard-library entry points, grouped into 32 emitted models per width because some methods share a machine. All 64 emissions matched byte for byte. Existing contracts and proofs required no edits. The historical replay passed all 24 initial sessions and all 24 edited sessions. Four deliberately weak fixed attempts still failed. The two new Unicode entry points bring coverage to 44. The four Vergo self-checks passed. The Go suite also passed with Lean absent.

**Gate status.** The first uncached script run passed vet, self-verification and every package except the CLI, which hit the former 30-minute package timeout during TestSortSourceMutation. A separate run passed TestSortCLI on both widths and TestSortSourceMutation. The second full run was interrupted after self-verification. The script now allows 60 minutes for the Go package, leaving the Lean limits unchanged. The results here combine runs. Require a clean uninterrupted script run before merge.

For a matched comparison, run both binaries on an archive of Vergo 16033a1 with GOMAXPROCS=2, alternating order. We repeated the scan after observing a cold package load in the first trial. Values below are median wall time and maximum Linux wait4 RSS across runs. RSS measures the largest process rather than the simultaneous sum. Other verification jobs ran concurrently, so small differences are inconclusive.

| Operation | Repetitions per build | Baseline | Milestone 6 |
|---|---:|---:|---:|
| Warm scan --json | 6 | 2.21 s / 370 MiB | 2.19 s / 370 MiB |
| verify --json, four checks | 3 | 19.15 s / 538 MiB | 18.76 s / 540 MiB |

## Next language experiment

A disposable discovery-only overlay on the baseline relaxed one blocker at a time and stopped before body lowering. The receiver experiment ignored receiver constraints entirely, so it gives a generous upper bound. The string experiment accepted plain string arguments and results. Counts are for amd64.

| First blocker | Declarations | Signature clears | Other argument | Result | Other signature |
|---|---:|---:|---:|---:|---:|
| Vergo string argument | 65 | 33 | 22 | 10 | 0 |
| Isopleth string argument | 106 | 48 | 31 | 27 | 0 |
| Vergo receiver | 105 | 8 | 84 | 12 | 1 |
| Isopleth receiver | 457 | 61 | 296 | 95 | 5 |

For the string experiment, start with byte-exact equality and switches. Probe Vergo's number, unsignedWidth and narrow helpers, then count real bodies that survive in both repositories. Include invalid UTF-8 and embedded zero bytes. Keep iteration and general pointer aliasing separate. Even removing every receiver restriction left most declarations blocked at the next signature check.

The subsequent [bbolt trial](bbolt-pilot.md) gives a concrete alternative for the next milestone. Prioritize uint16 and read-only pointer receivers if the goal is to prove page flag validation. The native oracle and mutation witness are already available.
