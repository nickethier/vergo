# Vergo roadmap

Completed milestones are listed [below](#completed-milestones). Two of the four Milestone 44 standard-library targets remain blocked at runtime or assembly boundaries. Ongoing work covers semantic consolidation, native conformance, Quint testing and logical verification. The original plan and acceptance targets for Milestones 1–44 are kept in the [roadmap history](roadmap-history.md).

The goal is unchanged. An agent should be able to take a Go function and a reviewed contract, identify the remaining proof obligations, supply Lean proofs and replay them after a source change. For distributed code, an agent should be able to check a Go service against a Quint model under fault schedules and keep every counterexample as a regression.

## Current work

### Logical IR and proof engines

The [verification architecture](architecture.md) makes a validated plan the common input to proof engines. L0 established the [shared contracts](logical-contracts.md) in [#408](https://github.com/nickethier/vergo/pull/408). L1 added [validated scalar obligations](../internal/logic/README.md), canonical identities and concrete evaluation in [#410](https://github.com/nickethier/vergo/pull/410). L2 [#412](https://github.com/nickethier/vergo/pull/412) generates a complete plan from source. L4 [#413](https://github.com/nickethier/vergo/pull/413) checks one derivation against an independently supplied obligation. L3 and L5 share the [single-obligation dispatch contract](logical-contracts.md#single-obligation-dispatch). A successful check leaves all dependencies to be discharged separately. Production Lean verification remains authoritative.

| Stage | Deliverable | Requires |
|---|---|---|
| [L0 #399](https://github.com/nickethier/vergo/issues/399) | Define the verification architecture and trust model | PR #398 |
| [L1 #400](https://github.com/nickethier/vergo/issues/400) | Build a validated, canonical logical IR | L0 |
| [L2 #401](https://github.com/nickethier/vergo/issues/401) | [Generate scalar plans and caller obligations](logical-ir.md#l2-generation) from current Go rules | L1 |
| [L3 #402](https://github.com/nickethier/vergo/issues/402) | [Audit scalar obligations with fresh and persistent Lean](verification-engines.md#l3-implementation-and-comparison) | L2 |
| [L4 #403](https://github.com/nickethier/vergo/issues/403) | [Check v1 native certificates](native-certificates.md) with a bounded Go kernel | L1 |
| [L5 #404](https://github.com/nickethier/vergo/issues/404) | [Search for scalar certificates and witnesses](../internal/native) in Go | L2, L4 |
| [L6 #405](https://github.com/nickethier/vergo/issues/405) | Replay native certificates in Lean | L3, L5 |
| [L7 #406](https://github.com/nickethier/vergo/issues/406) | Reuse checked obligations incrementally | L6 |
| [L8 #407](https://github.com/nickethier/vergo/issues/407) | Extend logical coverage to loops and storage | L7 |

### Modular contracts

[Implementation tracker #422](https://github.com/nickethier/vergo/issues/422) consolidates [discussion #384](https://github.com/nickethier/vergo/discussions/384). The proposed pilot checks one function’s guarantees and every reached direct call in the selected build. A caller needs no authored rule. Keep rules for independent properties and Quint models for event sequences.

In test files, `ContractF` defaults to the package function `F`. A leading `c.For(target)` selects a function explicitly regardless of suffix, including imported functions and method expressions. Binding a target does not grant a proof. Support equivalent inline clauses behind a constant-false guard. Unguarded closures changed caller inlining in the [compiler experiment](https://github.com/nickethier/vergo/discussions/384#discussioncomment-20965484). Recheck the exact marker API against both functions and callers.

| Stage | Deliverable | Requires |
|---|---|---|
| [MC0 #423](https://github.com/nickethier/vergo/issues/423) | Define the contract semantics, scope and shared fixtures | L0–L2 |
| [MC1 #424](https://github.com/nickethier/vergo/issues/424) | Bind external Contract declarations to production functions | MC0 |
| [MC2 #425](https://github.com/nickethier/vergo/issues/425) | Support guarded inline declarations and test compiler impact | MC1 |
| [MC3 #426](https://github.com/nickethier/vergo/issues/426) | Inventory direct callers and preserve call-site coverage | MC0 |
| [MC4 #427](https://github.com/nickethier/vergo/issues/427) | Generate scalar implementation roots and check predicate safety | MC1 |
| [MC5 #428](https://github.com/nickethier/vergo/issues/428) | Check ordinary caller roots and replay violations | MC3, MC4 |
| [MC6 #429](https://github.com/nickethier/vergo/issues/429) | Reuse checked postconditions across call boundaries | MC5 |
| [MC7 #430](https://github.com/nickethier/vergo/issues/430) | Expose coverage, diagnostics and the scalar pilot in CI | MC2, MC6 |
| [MC8 #431](https://github.com/nickethier/vergo/issues/431) | Bind incremental evidence and review production readiness | MC7, L7 |
| [MC9a #432](https://github.com/nickethier/vergo/issues/432) | Generate implicit Go safety obligations at execution sites | MC5, L8 for storage |
| [MC9b #433](https://github.com/nickethier/vergo/issues/433) | Extend contracts to loops and mutable state using L8 | MC6, MC9a, L8 |
| [MC10 #434](https://github.com/nickethier/vergo/issues/434) | Suggest sufficient preconditions without changing verification | MC9a |

Extend L2’s path-sensitive checks from reviewed predicates in selected rules to production function roots. Preserve every site even when claims share an ID. A caller may use a checked guarantee only after proving its preconditions at that site. Require audited Lean evidence across the complete pilot plan. L6 is needed for exact native replay. Keep experimental results outside production receipts and inferred conditions out of assumptions.

MC7 targets pure, acyclic scalar functions. Both forms must prove the guarded quota caller and reproduce the invalid wrapper call. Report unresolved callers separately. Review production adoption in MC8.

### Proof performance experiments

Merged in [#398](https://github.com/nickethier/vergo/pull/398). The [shared corpus and measurements](../internal/proofbench/README.md) cover the [production baseline](https://github.com/nickethier/vergo/issues/394), [persistent Lean process](https://github.com/nickethier/vergo/issues/395), [direct expressions](https://github.com/nickethier/vergo/issues/396) and [typed Go representation](https://github.com/nickethier/vergo/issues/397). CI now runs the scalar corpus through one persistent worker and fresh controls. The [shared launcher](https://github.com/nickethier/vergo/issues/388) pins the toolchain and isolates imports. Production proofs and audits still use fresh processes. The production adapter remains part of [L3](https://github.com/nickethier/vergo/issues/402).

### Reliability and consolidation

The [work list](https://github.com/nickethier/vergo/issues/382) puts reliability and consolidation ahead of new features. The [replay watchdog](https://github.com/nickethier/vergo/issues/385) waits for an active timeout callback before the campaign uses its report again. When a [Protobuf rule](https://github.com/nickethier/vergo/issues/369) compares a known type with a type read from a message, Vergo reports the unsupported operation and continues checking the other rules. The [compiler cleanup](https://github.com/nickethier/vergo/issues/386) uses wrapped Go errors to select retries for maps, pointers, slices, interfaces, outside calls and large models. The compiler follows the cause through nested calls and speculative copies. Changing the diagnostic or the source filename leaves that choice unchanged.

### Standard-library coverage and map results

[Direct standard library coverage](stdlib-coverage.md) tracks the four-package scan of strings, slices, cmp and maps on both releases and widths. [#77](https://github.com/nickethier/vergo/issues/77) (direct coverage and the strings cuts proofs) and [#75](https://github.com/nickethier/vergo/issues/75) (returned map identity and pure Go shallow copies) are merged.

| Issue | Goal | State |
|---|---|---|
| [#76](https://github.com/nickethier/vergo/issues/76) | Quantify independent iteration orders for stable maps, beginning with all six orders of a three-key map. Extends [Milestone 43](milestones/milestone-43.md#independent-orders). | Merged in [#163](https://github.com/nickethier/vergo/pull/163). Each dynamic traversal has its own witness. |
| [#78](https://github.com/nickethier/vergo/issues/78) | Establish checked external boundaries for [strings.Compare](milestones/milestone-44-compare.md) and [maps.Clone](milestones/milestone-44-clone.md). | Open. Split into [#88](https://github.com/nickethier/vergo/issues/88) (assembly and ABI) and [#89](https://github.com/nickethier/vergo/issues/89) (interface conversion and runtime.mapclone). |

### Real module coverage

[Real module coverage](module-coverage.md) scans a pinned set of popular Go modules and estimates how many functions each compiler improvement would unlock. Use it to choose the next language work. CI refreshes it on main after each merge.

### Go rules about structs

[Rule coverage](rule-coverage.md) proves a fixed set of ordinary Go rules about a small service and shows how many Vergo settles. CI refreshes it on main after each merge. A rule can build a struct, or take one by value, and call its pointer methods ([Milestone 49](milestones/milestone-49.md)). The struct can have fields that Vergo cannot model ([Milestone 51](milestones/milestone-51.md)). It can also take pointers ([Milestone 54](milestones/milestone-54.md)) and call a constructor that returns a new struct ([Milestone 57](milestones/milestone-57.md)), or nil with an error ([Milestone 59](milestones/milestone-59.md)). The constructor can also set fields that Vergo cannot model, such as a map ([Milestone 61](milestones/milestone-61.md)). A rule can depend on package variables, including lookup tables ([Milestone 64](milestones/milestone-64.md)). It can take maps and pass them to functions that read them ([Milestone 66](milestones/milestone-66.md)) or loop over them ([Milestone 78](milestones/milestone-78.md)). It can call functions with a `...` parameter ([Milestone 68](milestones/milestone-68.md)). A method can return its receiver, so that a rule can chain calls ([Milestone 69](milestones/milestone-69.md)). Code that only reads can follow pointers that may be nil ([Milestone 73](milestones/milestone-73.md)). A loop can call the methods of a local struct ([Milestone 80](milestones/milestone-80.md)). A function can lend its struct to another function, also as an interface such as `io.ByteReader` ([Milestone 83](milestones/milestone-83.md)).

The standard proofs cover sums, products, quotients, wrapping, bit masks, constant tables and the order of strings. They also cover a rule that contains one loop, or calls one function with a loop and uses its result ([Milestone 53](milestones/milestone-53.md)). The inputs can be slices of strings, Booleans and structs ([Milestone 55](milestones/milestone-55.md)), and the functions can build slices and return them ([Milestone 63](milestones/milestone-63.md)) or fill them by index ([Milestone 75](milestones/milestone-75.md)). They can also append to an argument or a field, as in `c.Items = append(c.Items, s)` ([Milestone 65](milestones/milestone-65.md)) and shorten a slice ([Milestone 76](milestones/milestone-76.md)). Next are methods on named slices. Two loops in one rule are deferred: the only benchmark rule that needs them, `RuleTotalNonNegative`, is false for huge slices, and Vergo is not expected to prove many rules that compare two loops.

### Distributed services and Quint

[Test a Go service against a Quint model](quint-testing.md) is the user guide, and the [reference](quint-reference.md) has the details. Phases 1–3.5a are merged. They cover the model runner, reverse trace validation, fault simulation with causal monitors, deterministic clocks and datagram deadlines, regression scaffolding, campaign inspection, a fenced lease, DNS and TURN pilots and bounded reachability witnesses at the safety depth, and structured bounded witnesses for fenced resource recovery. Since then, `vergo setup -quint` installs Quint, [`vergo connect`](quint-testing.md#connect-your-own-model) writes the Go test for a model, results name actions that were never tested, and a failure shows every step with the values of the model and the code. `vergo connect` tries the model before it writes a test, and prepares the directory for saved failures. `vergo model add` copies the network, connection, crash, lease and deadline modules into a user's module, [a guide](quint-messages.md) shows how to test code that sends messages, and a failed `pkg/trace` check shows the events with the state after each. `pkg/simclock` also has tickers, sleeps and context timeouts, so a model can decide when those of a service fire. `simnet.Streams` carries TCP-style connections, so `net/http` and gRPC run in a model test unchanged. There are examples for both. [`vergo shrink`](quint-testing.md#find-a-shorter-run) now leaves steps out of a failing run and lets Quint compute the rest. [`vergo hunt`](quint-testing.md#search-for-longer) tries new random runs for as long as the user wants. A [workflow](../.github/workflows/quint-install.yml) installs Quint and runs the starter on Linux and macOS, on x64 and ARM. [How far does the fenced lease check reach?](deeper-schedules.md) records the current schedule depth limits.

### Semantic consolidation

The [consolidation checkpoint](consolidation.md) and [semantic path inventory](semantic-cleanup.md) record which decisions are now made once and which boundaries stay observable. Review items #61–#72, and the #74 cleanup, are merged. Keep the inventory current when a new feature adds a lowering path, and add a row before removing a retained boundary.

### Native conformance

[Native conformance protocol v1](native-conformance.md) compares compiled Go with the generated Lean model through `vergo conform`. The supporting reports cover [bounded and guard-directed inputs](conformance-domains.md), [coverage-guided fuzzing](conformance-fuzz.md), [independent Lean specifications](conformance-specs.md), [machine traces](conformance-traces.md) and [record and slice heaps](conformance-heaps.md). Issues #103–#117 are merged.

## Completed milestones

| Milestones | Capability | Reports |
|---|---|---|
| Phases 1–2 | Acyclic scalar code, byte loops and the first `slices.Index` proof | [Phase 1](phase-1.md) · [Phase 2](phase-2.md) |
| 1–4 | Read-only slices, ordered search, agent-maintained proofs and writable slices through `slices.Sort` | [Scans](scans.md) · [Ordered](ordered.md) · [Obligations](obligations.md) · [Mutation](mutation.md) · [Consolidation](consolidation.md) |
| 5 | Module workflow: discovery, authoring, verification and evidence freshness | [Plan](milestones/milestone-5.md) · [Results](milestones/milestone-5-results.md) · [Modules](modules.md) |
| 6 | Typed Lean rendering and signed predicates | [Plan](milestones/milestone-6.md) · [Results](milestones/milestone-6-results.md) |
| 7–9 | bbolt page classification, header updates and metadata (54 targets on both widths) | [M7](milestones/milestone-7-results.md) · [M8](milestones/milestone-8-results.md) · [M9](milestones/milestone-9-results.md) · [Pilot](bbolt-pilot.md) |
| 10 | Named slice receivers and ordered writes | [M10](milestones/milestone-10.md) |
| 11–22 | Integer composition, conditional mutation, general control flow, typed collections, strings, memory identity, slice storage, maps, generics, closures, interfaces and panic recovery | [M11](milestones/milestone-11.md) · [M12](milestones/milestone-12.md) · [M13](milestones/milestone-13.md) · [M14](milestones/milestone-14.md) · [M15](milestones/milestone-15.md) · [M16](milestones/milestone-16.md) · [M17](milestones/milestone-17.md) · [M18](milestones/milestone-18.md) · [M19](milestones/milestone-19.md) · [M20](milestones/milestone-20.md) · [M21](milestones/milestone-21.md) · [M22](milestones/milestone-22.md) |
| 23–24 | Semantic consolidation, then one helper across map writes, aliased records and typed loops | [M23](milestones/milestone-23.md) · [M24](milestones/milestone-24.md) |
| 25–30 | Function effects, memory on failure, read-only and writable helper arguments, loops across calls and mutable loop state | [M25](milestones/milestone-25.md) · [M26](milestones/milestone-26.md) · [M27](milestones/milestone-27.md) · [M28](milestones/milestone-28.md) · [M29](milestones/milestone-29.md) · [M30](milestones/milestone-30.md) |
| 31–36 | Nested records, typed arrays and slices, strings, local maps, slice aliasing and pointer identity | [M31](milestones/milestone-31.md) · [M32](milestones/milestone-32.md) · [M33](milestones/milestone-33.md) · [M34](milestones/milestone-34.md) · [M35](milestones/milestone-35.md) · [M36](milestones/milestone-36.md) |
| 37–42 | Generic composition, function values, mutable closures, interface values, cross-frame unwinding and tail recursion | [M37](milestones/milestone-37.md) · [M38](milestones/milestone-38.md) · [M39](milestones/milestone-39.md) · [M40](milestones/milestone-40.md) · [M41](milestones/milestone-41.md) · [M42](milestones/milestone-42.md) |
| 43 | Stable map iteration over both orders of a Boolean-keyed map | [M43](milestones/milestone-43.md) |
| 44 | Standard-library integration | See below |
| From 45 | More of ordinary Go code, and automatic proofs of Go rules | [List](milestones/README.md) |

Other reports: [value records](records.md), [standard-library records](stdlib-records.md) in net/netip and image, [multi-transition machines](machines.md) and [invariants over finite traces](invariants.md).

### Milestone 44 targets

Replay used Go 1.26.12 and 1.27.5 on linux/386 and linux/amd64.

| Installed target | Result and boundary |
|---|---|
| [slices.IndexFunc](milestones/milestone-44-indexfunc.md) | Replayed the first-match proofs for three predicates on byte slices. |
| [slices.Delete](milestones/milestone-44-delete.md) | Proved the retained prefix and suffix, cleared spare cells and invalid-interval behavior on a private uint64 copy with nonnegative bounds. |
| [strings.Compare](milestones/milestone-44-compare.md) | Blocked at an assembly call. Tracked in [#88](https://github.com/nickethier/vergo/issues/88). |
| [maps.Clone](milestones/milestone-44-clone.md) | Blocked at interface conversion before IR generation. Returned map identity ([#75](https://github.com/nickethier/vergo/issues/75)) is now modeled and a pure Go shallow copy is proved. The runtime path is tracked in [#89](https://github.com/nickethier/vergo/issues/89). |

## Review and delivery

Give each independent change its own PR. Stack dependent changes on the branch that supplies their prerequisite. Before opening a PR, review the diff against its parent, run targeted checks and document the supported subset, remaining rejections and any trusted lowering steps. Recheck the combined tree before merging sibling changes.

Use the [shared replay helpers](../internal/core/oracle_replay_test.go) and the [M24 differential test](../internal/core/composition_oracle_test.go) as a reference. Compare native Go, fresh and JSON-restored IR, executable Lean and quoted Lean on linux/386 and linux/amd64 when applicable. For infrastructure changes, exercise existing call sites and corrupt the derived evidence or serialized IR. Follow the [CI tiers](testing-and-ci.md) for full regression runs.

## Evidence required for every target

1. **Identify the program.** Load the actual package and record source, dependency, build, toolchain, specialization, IR, contract and proof identities. Keep adapted examples labeled separately.
2. **Check both claims.** Report translation agreement and algorithm correctness independently. List trusted steps and unsupported operations. Never count an exhausted budget or failed proof as a counterexample.
3. **Try to break it.** Compare native Go, IR evaluation and generated Lean on boundary inputs. Hold the IR fixed and corrupt the renderer. Separately mutate Go behavior under the original contract and record a distinguishing input where safe.
4. **Replay from scratch.** Run the [verification suite](../scripts/verify.sh) and check target-specific proofs. Report any new frontend rules required per target. A toolchain upgrade triggers fresh extraction and replay.

## Longer-term work

Plan concurrency and the Go memory model, complex numbers, unsafe memory and layout, reflection, package initialization and external effects separately. The milestones above cover a growing sequential subset. The Quint track tests concurrent and distributed behavior against models but does not prove it.

## Source map

The standard-library targets follow the Go 1.26.12 sources in [slices.go](https://github.com/golang/go/blob/go1.26.12/src/slices/slices.go), [sort.go](https://github.com/golang/go/blob/go1.26.12/src/slices/sort.go), [zsortordered.go](https://github.com/golang/go/blob/go1.26.12/src/slices/zsortordered.go), [cmp.go](https://github.com/golang/go/blob/go1.26.12/src/cmp/cmp.go) and [bits.go](https://github.com/golang/go/blob/go1.26.12/src/math/bits/bits.go). The installed source selected by the build manifest is authoritative for replay.
