# Vergo roadmap

**Status on 2026-12-20.** Milestones 1–44 are complete. Two of the four Milestone 44 standard-library targets remain blocked at runtime or assembly boundaries. Since Milestone 44, work has moved to three tracks: semantic consolidation, native conformance and Quint model-based testing of distributed Go services. The original plan and acceptance targets for Milestones 1–44 are kept in the [roadmap history](roadmap-history.md).

The goal is unchanged. An agent should be able to take a Go function and a reviewed contract, identify the remaining proof obligations, supply Lean proofs and replay them after a source change. For distributed code, an agent should be able to check a Go service against a Quint model under fault schedules and keep every counterexample as a regression.

## Current work

### Standard-library coverage and map results

| Issue | Goal | State |
|---|---|---|
| [#75](https://github.com/nickethier/vergo/issues/75) | Represent map results with object identity, presence and shallow sharing. Return the input map, a fresh copy and nil separately. | In review as [#160](https://github.com/nickethier/vergo/pull/160) |
| [#76](https://github.com/nickethier/vergo/issues/76) | Quantify independent iteration orders for stable maps, beginning with all six orders of a three-key map. Extends [Milestone 43](milestone-43.md). | Open |
| [#77](https://github.com/nickethier/vergo/issues/77) | Measure and expand direct verification of unmodified functions in strings, slices, cmp and maps on both releases and widths. | In review as [#159](https://github.com/nickethier/vergo/pull/159) |
| [#78](https://github.com/nickethier/vergo/issues/78) | Establish checked external boundaries for [strings.Compare](milestone-44-compare.md) and [maps.Clone](milestone-44-clone.md). | Open. Split into [#88](https://github.com/nickethier/vergo/issues/88) (assembly and ABI) and [#89](https://github.com/nickethier/vergo/issues/89) (interface conversion and runtime.mapclone). |

### Distributed services and Quint

[Test a Go service against a Quint model](quint-testing.md) is the user guide. Phases 1–3.4 are merged. They cover the model runner, reverse trace validation, fault simulation with causal monitors, deterministic clocks and datagram deadlines, regression scaffolding, campaign inspection, a fenced lease, DNS and TURN pilots and bounded reachability witnesses at the safety depth. [How far does the fenced lease check reach?](deeper-schedules.md) records the current schedule depth limits.

Phase 3.5a, which requires structured bounded witnesses for fenced resource recovery, is in review as [#158](https://github.com/nickethier/vergo/pull/158).

### Semantic consolidation

The [consolidation checkpoint](consolidation.md) and [semantic path inventory](semantic-cleanup.md) record which decisions are now made once and which boundaries stay observable. Review items #61–#72, and the #74 cleanup, are merged. Keep the inventory current when a new feature adds a lowering path, and add a row before removing a retained boundary.

### Native conformance

[Native conformance protocol v1](native-conformance.md) compares compiled Go with the generated Lean model through `vergo conform`. The supporting reports cover [bounded and guard-directed inputs](conformance-domains.md), [coverage-guided fuzzing](conformance-fuzz.md), [independent Lean specifications](conformance-specs.md), [machine traces](conformance-traces.md) and [record and slice heaps](conformance-heaps.md). Issues #103–#117 are merged.

## Completed milestones

| Milestones | Capability | Reports |
|---|---|---|
| Phases 1–2 | Acyclic scalar code, byte loops and the first `slices.Index` proof | [Phase 1](phase-1.md) · [Phase 2](phase-2.md) |
| 1–4 | Read-only slices, ordered search, agent-maintained proofs and writable slices through `slices.Sort` | [Scans](scans.md) · [Ordered](ordered.md) · [Obligations](obligations.md) · [Mutation](mutation.md) · [Consolidation](consolidation.md) |
| 5 | Module workflow: discovery, authoring, verification and evidence freshness | [Plan](milestone-5.md) · [Results](milestone-5-results.md) · [Modules](modules.md) |
| 6 | Typed Lean rendering and signed predicates | [Plan](milestone-6.md) · [Results](milestone-6-results.md) |
| 7–9 | bbolt page classification, header updates and metadata (54 targets on both widths) | [M7](milestone-7-results.md) · [M8](milestone-8-results.md) · [M9](milestone-9-results.md) · [Pilot](bbolt-pilot.md) |
| 10 | Named slice receivers and ordered writes | [M10](milestone-10.md) |
| 11–22 | Integer composition, conditional mutation, general control flow, typed collections, strings, memory identity, slice storage, maps, generics, closures, interfaces and panic recovery | [M11](milestone-11.md) · [M12](milestone-12.md) · [M13](milestone-13.md) · [M14](milestone-14.md) · [M15](milestone-15.md) · [M16](milestone-16.md) · [M17](milestone-17.md) · [M18](milestone-18.md) · [M19](milestone-19.md) · [M20](milestone-20.md) · [M21](milestone-21.md) · [M22](milestone-22.md) |
| 23–24 | Semantic consolidation, then one helper across map writes, aliased records and typed loops | [M23](milestone-23.md) · [M24](milestone-24.md) |
| 25–30 | Function effects, memory on failure, read-only and writable helper arguments, loops across calls and mutable loop state | [M25](milestone-25.md) · [M26](milestone-26.md) · [M27](milestone-27.md) · [M28](milestone-28.md) · [M29](milestone-29.md) · [M30](milestone-30.md) |
| 31–36 | Nested records, typed arrays and slices, strings, local maps, slice aliasing and pointer identity | [M31](milestone-31.md) · [M32](milestone-32.md) · [M33](milestone-33.md) · [M34](milestone-34.md) · [M35](milestone-35.md) · [M36](milestone-36.md) |
| 37–42 | Generic composition, function values, mutable closures, interface values, cross-frame unwinding and tail recursion | [M37](milestone-37.md) · [M38](milestone-38.md) · [M39](milestone-39.md) · [M40](milestone-40.md) · [M41](milestone-41.md) · [M42](milestone-42.md) |
| 43 | Stable map iteration over both orders of a Boolean-keyed map | [M43](milestone-43.md) |
| 44 | Standard-library integration | See below |

Other reports: [value records](records.md), [standard-library records](stdlib-records.md) in net/netip and image, [multi-transition machines](machines.md) and [invariants over finite traces](invariants.md).

### Milestone 44 targets

Replay used Go 1.26.12 and 1.27.5 on linux/386 and linux/amd64.

| Installed target | Result and boundary |
|---|---|
| [slices.IndexFunc](milestone-44-indexfunc.md) | Replayed the first-match proofs for three predicates on byte slices. |
| [slices.Delete](milestone-44-delete.md) | Proved the retained prefix and suffix, cleared spare cells and invalid-interval behavior on a private uint64 copy with nonnegative bounds. |
| [strings.Compare](milestone-44-compare.md) | Blocked at an assembly call. Tracked in [#88](https://github.com/nickethier/vergo/issues/88). |
| [maps.Clone](milestone-44-clone.md) | Blocked at the map result and a bodyless runtime helper. Tracked in [#75](https://github.com/nickethier/vergo/issues/75) and [#89](https://github.com/nickethier/vergo/issues/89). |

## Review and delivery

Give each independent change its own PR. Stack dependent changes on the branch that supplies their prerequisite. Before opening a PR, review the diff against its parent, run targeted checks and document the supported subset, remaining rejections and any trusted lowering steps. Recheck the combined tree before merging sibling changes.

Use the [shared replay helpers](../internal/core/oracle_replay_test.go) and the [M24 differential test](../internal/core/composition_oracle_test.go) as a reference. Compare native Go, fresh and JSON-restored IR, executable Lean and quoted Lean on linux/386 and linux/amd64 when applicable. For infrastructure changes, exercise existing call sites and corrupt the derived evidence or serialized IR. Follow the [CI tiers](testing-and-ci.md) for full regression runs.

## Evidence required for every target

1. **Identify the program.** Load the actual package and record source, dependency, build, toolchain, specialization, IR, contract and proof identities. Keep adapted examples labeled separately.
2. **Check both claims.** Report translation agreement and algorithm correctness independently. List trusted steps and unsupported operations. Never count an exhausted budget or failed proof as a counterexample.
3. **Try to break it.** Compare native Go, IR evaluation and generated Lean on boundary inputs. Hold the IR fixed and corrupt the renderer. Separately mutate Go behavior under the original contract and record a distinguishing input where safe.
4. **Replay from scratch.** Run the [verification suite](../scripts/verify.sh) and check target-specific proofs. Report any new frontend rules required per target. A toolchain upgrade triggers fresh extraction and replay.

## Longer-term work

Plan concurrency and the Go memory model, floating-point and complex arithmetic, unsafe memory and layout, reflection, package initialization and external effects separately. The milestones above cover a growing sequential subset. The Quint track tests concurrent and distributed behavior against models but does not prove it.

## Source map

The standard-library targets follow the Go 1.26.12 sources in [slices.go](https://github.com/golang/go/blob/go1.26.12/src/slices/slices.go), [sort.go](https://github.com/golang/go/blob/go1.26.12/src/slices/sort.go), [zsortordered.go](https://github.com/golang/go/blob/go1.26.12/src/slices/zsortordered.go), [cmp.go](https://github.com/golang/go/blob/go1.26.12/src/cmp/cmp.go) and [bits.go](https://github.com/golang/go/blob/go1.26.12/src/math/bits/bits.go). The installed source selected by the build manifest is authoritative for replay.
