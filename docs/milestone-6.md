# Milestone 6 — Generalize Lean rendering and prove signed predicates

**Original plan.** [Implementation and results](milestone-6-results.md) · [Vergo baseline](https://github.com/nickethier/vergo/tree/16033a1555c47d08ccb3214c9136737e25c348a1) · [Previous pilot](milestone-5-results.md) · [Trust boundary](consolidation.md)

## Decision

Make the Lean interface a checked consequence of the typed IR, target width and observable effects. Start with acyclic predicates. Prove that moving the same comparison between a free function, a method and a helper preserves its meaning. Then support signed widening, int64 and int32 including rune. Use real code in three repositories as the acceptance test.

The first reproduction is the standalone `func matrixPassed(required, completed, passed int) bool` from the self-verification experiment. Its predicate is `required > 0 && completed == required && passed == required`. The old renderer rejects this signature. The [shipping method](../cmd/vergo/verify.go) also checks Failed. Compare on Failed = 0 or use an equivalent four-argument fixture. Keep the production method and its existing contract intact.

## Measured starting point

Fresh scans with the merged binary, Go 1.26.12 and Lean 4.22.0 produced the same counts on linux/386 and linux/amd64. Counts below are per target architecture. All package loads succeeded.

| Module | Packages | Declarations | Renderable | Blocked |
|---|---:|---:|---:|---:|
| Vergo 16033a1 | 12 | 314 | 19, including 17 examples | 295 |
| [Isopleth 62e2501](https://github.com/nickethier/isopleth/tree/62e2501b9d5b79223fa346eb95a90d092421ea74) | 22 | 946 | 5 | 941 |

A scan candidate has passed extraction and rendering. A proof requires fresh verification. Count changes by qualified symbol and first blocker on each width. Track examples separately. A new helper in Vergo can change the denominator. Keep a copy of the baseline sources for the comparison.

String arguments account for 65 first blockers in Vergo and 106 in Isopleth. Receiver blockers account for 105 and 457 respectively. Neither count predicts how many functions would pass the next stage. Signed predicates offer a smaller experiment with exact expected results and clear boundary witnesses. Run a read-only census of the next blockers for strings and receivers before choosing Milestone 7.

## Renderer design

Keep the existing structured SSA, interpreter, deterministic CalleeN naming and module audit. [Render](../internal/core/render.go) currently propagates machine, mixed and words flags through calls. [layout](../internal/core/interface.go) combines representation, loop shape, historical binder names and result encoding. In particular its homogeneous int case expects an int result. [Authoring](../cmd/vergo/author.go) parses Lean declarations to reconstruct domains. This creates three places where a new signature can diverge.

Introduce one immutable rendering plan per validated graph. Build it before emitting text. The same plan supplies model declarations, quoted-program types, call checks, scan diagnostics and explain output. Keep executable expression lowering and quoted operations separate so agreement can detect translation errors.

| Decision | Source and invariant |
|---|---|
| Value representation | Resolve each IR type to signedness, width, Lean type, legal input domain and literal encoding. Include fields, slots, tuple components and slice elements. Width comes from Program.Bits for int and uint. Preserve existing opaque abstractions. |
| Function boundary | Describe parameters, direct or tuple results, possible panic, loop exhaustion and writable state explicitly. A pure predicate returns Bool. Distinguish panic from exhaustion even where an existing interface collapses them. Reject a new interface that would silently lose an effect. |
| Calls | Plan children before callers and record argument, return, effect and namespace bindings per edge. Resolve supported self-recursion against the declared signature. Validate each edge before emitting either model. Refuse an unrepresentable coercion with the caller, callee and position. |
| Compatibility | Keep existing proof-facing names, padding, Nat/Int/BitVec choices and result wrappers in explicit boundary adapters. Keep spec eligibility in compatible. An adapter may rearrange or convert values under checked domain rules. It may never choose the Go operation or drop a guard. |
| Authoring and evidence | Return structured binder and domain data with rendered text. Use it in add, explain and obligations. Record selected widths, assumptions and adapter identity in evidence. Include every semantic change in the existing digest chain. |

First populate the plan in parallel with current decisions in tests. Compare all existing interfaces, then switch each consumer and delete the superseded decision code. Migrate scalar and record boundaries first, then helper calls, scans, writable loops and machines. Keep loop scheduling, fuel and termination proofs unchanged. A helper using a different integer width must not retype a sibling. No new signature-specific renderer mode, function-name dispatch or unchecked fallback.

### Signed semantics

Use Lean Int at new signed predicate boundaries, with explicit representable bounds in the contract or a proof over all Int. Require bounds where they matter for agreement. A Go rune is int32, including negative values, surrogates and values beyond Unicode's maximum. A name predicate must see those inputs.

- Phase one permits constants, comparison, Boolean composition, branching, multiple results and supported calls. Widen int32 to int64, int32 to int and int to int64 by mathematical value. Identity-width conversions preserve sign. Test both target widths from one host.
- Centralize width and signedness for lowering, validation, constants, native IR evaluation and Lean emission. Audit every existing `t == "int"` and numeric-operation whitelist. Adding a signed type to a shared predicate must not enable unsigned division, complement or shifting rules accidentally.
- Preserve existing checked arithmetic and midpoint behavior. Reject unimplemented operations on new types at the earliest reliable source location. Never infer unbounded Go arithmetic from a Lean Int binder. For a later wrapping operation use a width-indexed two's-complement definition and compare independently against native Go.
- Add malformed IR tests for out-of-range constants, mismatched operand widths, missing conversions, invalid return types and incompatible call edges. Unsupported narrowing, division, shifts and signed/unsigned conversions remain explicit blockers unless covered by a separately reviewed extension.

## Experiments and release targets

Every required row runs on both widths with unchanged Go bodies and independently reviewed contracts. Check a semantics-preserving rewrite and a deliberate regression in disposable copies. The Go oracle supplies witnesses. A failed tactic alone cannot identify a bad input.

| Target | Required property | Distinguishing experiment |
|---|---|---|
| Public matrix fixture | The free function accepts exactly equal positive counts. Check method and helper forms under the same conditions. | Admit zero. The all-zero input must fail. Move a comparison to a cross-package helper and add an unrelated unsigned sibling. |
| Isopleth ir.inRange | lo ≤ v ≤ 2147483647 for representable Go ints. | Exclude the upper endpoint. Also test v = 2147483648 only on amd64 and negative lower bounds on both. |
| Isopleth ir.validExponent | n fits a signed 32-bit integer for every int64 input. | Drop the lower bound. Use −2147483649 on both targets. |
| Isopleth ir.IsNameRune | ASCII letters and underscore at every index. Digits and hyphen only at positive indices. | Change positive to nonnegative. Use hyphen at index zero, plus negative index, non-ASCII and negative rune cases. |
| unicode/utf8.ValidRune | Exactly Unicode scalar values, 0 through 0x10FFFF excluding 0xD800 through 0xDFFF. | Admit the first surrogate or reject the last valid rune. Include −1 and 0x110000. |
| unicode/utf16.IsSurrogate | Exactly the closed surrogate interval for all int32 inputs. | Move either endpoint by one. Share the independently defined surrogate predicate with the UTF-8 contract where practical. |

**Stretch target for Vergo itself.** Prove [core.signedBounds](../internal/core/eval.go) returns −2^(b−1) and 2^(b−1)−1 for b in {32, 64} on either host width. Its first blocker is an int64 result. The body also needs subtraction, a variable shift, unsigned-to-signed conversion and negation. Require explicit semantics for overflow and a negative shift count before accepting the whole function. A restricted user precondition cannot excuse mistranslating the other inputs. Record the exact remaining blocker if this extension is deferred.

## Execution order

| Stage | Owner and deliverable | Exit decision |
|---|---|---|
| A. Freeze | Integration owner captures both scans, original failing signature, interface snapshots and baseline proof digests. | Reproduce failure and green existing proofs before changing rendering. |
| B. Plan | Renderer owner defines the shared type, effect and call plan. A separate test owner builds the matrix fixtures and mutation harness against the frozen baseline. | Standalone, receiver, tuple and nested-call fixtures work. Existing public signatures and contracts still replay. |
| C. Expand | After B, frontend owner handles signed IR and Go evaluation. Lean owner implements the reviewed signed operations. CLI owner consumes plan metadata and reports first blockers. Split file ownership before parallel work. | Positive and negative differential cases agree across native Go, IR evaluation, executable Lean and quoted Lean. Unsupported cases fail closed. |
| D. Prove | Fresh proof authors independently cover the public fixture, standard library and private Isopleth targets. Freeze contracts before proof work. | Required rows pass using the installed CLI. No private Go source, receipts or generated model files enter Vergo. |
| E. Challenge | Independent reviewer mutates Go, then separately corrupts a sign extension, comparison or guard in one translation path with the IR held fixed. | Record which layer detected each mutation. A shared translation mistake must be caught by the independent oracle. Publish timings, coverage deltas and residual gaps. |

### Merge gates

1. Run `sh scripts/verify.sh` with Lean 4.22.0 and native or emulated 386 execution. Replay all 42 existing standard-library entry points, the quota and machine fixtures and the four Vergo self-checks. Rerun `python -B research/m3/replay.py` for the 24 frozen sessions and their edits. Keep historical digests immutable. Review any necessary compatibility migration separately.
2. Add two stdlib targets and three Isopleth targets. Require 44 stdlib entry points on both widths and 14 fresh Isopleth checks across seven functions, retaining the original eight. The matrix fixture is an additional public gate. Require zero lost baseline candidates on pinned sources or document and fix an unsound baseline acceptance before rebaselining.
3. Verify exit codes, stale receipts, unsupported diagnostics and exact binder domains on both widths. Record native boundary cases, signed extremes, deterministic randomized samples and mutation results. Keep the known Isopleth gzip fixture mismatch separate from proof results.
4. Report elapsed time, peak memory where measured and proof maintenance changes against matched runs. Investigate any new timeout or unexplained slowdown before merging. No change to the trusted boundary may go undocumented.

General pointer aliasing, string iteration, maps, floats, unrestricted arithmetic, new loop algorithms and Quint execution stay outside this milestone. A follow-up should rank features by additional real properties made provable after the first blocker is removed.
