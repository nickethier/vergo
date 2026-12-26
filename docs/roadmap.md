# Vergo roadmap

**Status on 2026-12-23.** Milestones 1–66, 69–71, 73–77, 80–85 and 90–95 are complete. Two of the four Milestone 44 standard-library targets remain blocked at runtime or assembly boundaries. Since Milestone 44, work has moved to three tracks: semantic consolidation, native conformance and Quint model-based testing of distributed Go services. The original plan and acceptance targets for Milestones 1–44 are kept in the [roadmap history](roadmap-history.md).

The goal is unchanged. An agent should be able to take a Go function and a reviewed contract, identify the remaining proof obligations, supply Lean proofs and replay them after a source change. For distributed code, an agent should be able to check a Go service against a Quint model under fault schedules and keep every counterexample as a regression.

## Current work

### Standard-library coverage and map results

[Direct standard library coverage](stdlib-coverage.md) tracks the four-package scan of strings, slices, cmp and maps on both releases and widths. [#77](https://github.com/nickethier/vergo/issues/77) (direct coverage and the strings cuts proofs) and [#75](https://github.com/nickethier/vergo/issues/75) (returned map identity and pure Go shallow copies) are merged.

| Issue | Goal | State |
|---|---|---|
| [#76](https://github.com/nickethier/vergo/issues/76) | Quantify independent iteration orders for stable maps, beginning with all six orders of a three-key map. Extends [Milestone 43](milestones/milestone-43.md#independent-orders). | Merged in [#163](https://github.com/nickethier/vergo/pull/163). Each dynamic traversal has its own witness. |
| [#78](https://github.com/nickethier/vergo/issues/78) | Establish checked external boundaries for [strings.Compare](milestones/milestone-44-compare.md) and [maps.Clone](milestones/milestone-44-clone.md). | Open. Split into [#88](https://github.com/nickethier/vergo/issues/88) (assembly and ABI) and [#89](https://github.com/nickethier/vergo/issues/89) (interface conversion and runtime.mapclone). |

### Real module coverage

[Real module coverage](module-coverage.md) scans a pinned set of popular Go modules and estimates how many functions each compiler improvement would unlock. Use it to choose the next language work, and refresh it with `go run ./internal/modbench -write` when a change widens what scan accepts.

### Go rules about structs

[Rule coverage](rule-coverage.md) proves a fixed set of ordinary Go rules about a small service and shows how many Vergo settles. Refresh it with `go run ./internal/rulebench -write` when a change widens what rules can do. A rule can build a struct, or take one by value, and call its pointer methods ([Milestone 49](milestones/milestone-49.md)). The struct can have fields that Vergo cannot model ([Milestone 51](milestones/milestone-51.md)). It can also take pointers ([Milestone 54](milestones/milestone-54.md)) and call a constructor that returns a new struct ([Milestone 57](milestones/milestone-57.md)), or nil with an error ([Milestone 59](milestones/milestone-59.md)). The constructor can also set fields that Vergo cannot model, such as a map ([Milestone 61](milestones/milestone-61.md)). A rule can depend on package variables, including lookup tables ([Milestone 64](milestones/milestone-64.md)). It can take maps and pass them to functions that read them ([Milestone 66](milestones/milestone-66.md)) or loop over them ([Milestone 78](milestones/milestone-78.md)). It can call functions with a `...` parameter ([Milestone 68](milestones/milestone-68.md)). A method can return its receiver, so that a rule can chain calls ([Milestone 69](milestones/milestone-69.md)). Code that only reads can follow pointers that may be nil ([Milestone 73](milestones/milestone-73.md)). A loop can call the methods of a local struct ([Milestone 80](milestones/milestone-80.md)). A function can lend its struct to another function, also as an interface such as `io.ByteReader` ([Milestone 83](milestones/milestone-83.md)).

The standard proofs cover sums, products, quotients, wrapping, bit masks, constant tables and the order of strings. They also cover a rule that contains one loop, or calls one function with a loop and uses its result ([Milestone 53](milestones/milestone-53.md)). The inputs can be slices of strings, Booleans and structs ([Milestone 55](milestones/milestone-55.md)), and the functions can build slices and return them ([Milestone 63](milestones/milestone-63.md)) or fill them by index ([Milestone 75](milestones/milestone-75.md)). They can also append to an argument or a field, as in `c.Items = append(c.Items, s)` ([Milestone 65](milestones/milestone-65.md)) and shorten a slice ([Milestone 76](milestones/milestone-76.md)). Next are methods on named slices. Two loops in one rule are deferred: the only benchmark rule that needs them, `RuleTotalNonNegative`, is false for huge slices, and Vergo is not expected to prove many rules that compare two loops.

### Distributed services and Quint

[Test a Go service against a Quint model](quint-testing.md) is the user guide. Phases 1–3.5a are merged. They cover the model runner, reverse trace validation, fault simulation with causal monitors, deterministic clocks and datagram deadlines, regression scaffolding, campaign inspection, a fenced lease, DNS and TURN pilots and bounded reachability witnesses at the safety depth, and structured bounded witnesses for fenced resource recovery. Since then, `vergo setup -quint` installs Quint, [`vergo connect`](quint-testing.md#connect-your-own-model) writes the Go test for a model, and results name actions that were never tested. [How far does the fenced lease check reach?](deeper-schedules.md) records the current schedule depth limits.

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
| 45 | Error results as a nil or non-nil flag | [M45](milestones/milestone-45.md) |
| 46 | Methods on structs with fields that have no model | [M46](milestones/milestone-46.md) |
| 47 | Strings, arrays and slices as struct fields | [M47](milestones/milestone-47.md) |
| 48 | Pointer methods with arguments, loops, calls and any results | [M48](milestones/milestone-48.md) |
| 49 | Pointer methods on local structs and struct inputs | [M49](milestones/milestone-49.md) |
| 50 | Methods on named numbers and Booleans | [M50](milestones/milestone-50.md) |
| 51 | Fields without a model in functions and rules | [M51](milestones/milestone-51.md) |
| 52 | Errors from fmt.Errorf and package variables | [M52](milestones/milestone-52.md) |
| 53 | Callers that decide on the result of a loop | [M53](milestones/milestone-53.md) |
| 54 | Pointer inputs with methods, in functions and rules | [M54](milestones/milestone-54.md) |
| 55 | Read-only slices of strings, Booleans and structs | [M55](milestones/milestone-55.md) |
| 56 | Tables of constants and rotations, also in other packages | [M56](milestones/milestone-56.md) |
| 57 | Functions that return a pointer to a new struct | [M57](milestones/milestone-57.md) |
| 58 | Strings that a loop keeps, takes and returns | [M58](milestones/milestone-58.md) |
| 59 | Constructors that return nil with an error | [M59](milestones/milestone-59.md) |
| 60 | Searches for one byte in a string | [M60](milestones/milestone-60.md) |
| 61 | Constructors of structs with maps, locks and callbacks | [M61](milestones/milestone-61.md) |
| 62 | Loops that call functions which can panic or return strings | [M62](milestones/milestone-62.md) |
| 63 | Functions that build slices and return them | [M63](milestones/milestone-63.md) |
| 64 | Package variables that only their declarations set | [M64](milestones/milestone-64.md) |
| 65 | Appends to fields and arguments | [M65](milestones/milestone-65.md) |
| 66 | Map arguments that a function only reads | [M66](milestones/milestone-66.md) |
| 67 | Methods that change a slice, a number or a string | [M67](milestones/milestone-67.md) |
| 68 | Variadic parameters | [M68](milestones/milestone-68.md) |
| 69 | Methods that return their receiver | [M69](milestones/milestone-69.md) |
| 70 | Calls to several functions with loops, also inside a loop | [M70](milestones/milestone-70.md) |
| 71 | Floating-point values, comparisons, constants and bit casts | [M71](milestones/milestone-71.md) |
| 72 | Floating-point arithmetic and conversions | [M72](milestones/milestone-72.md) |
| 73 | Reading through pointers that may be nil | [M73](milestones/milestone-73.md) |
| 74 | Indexes of every integer type | [M74](milestones/milestone-74.md) |
| 75 | Writes to new slices, and parts of slices | [M75](milestones/milestone-75.md) |
| 76 | Shorter slices | [M76](milestones/milestone-76.md) |
| 77 | Split a string | [M77](milestones/milestone-77.md) |
| 78 | Loops over a map argument | [M78](milestones/milestone-78.md) |
| 79 | Maps in struct fields that the code only reads | [M79](milestones/milestone-79.md) |
| 80 | Structs whose methods are called in a loop | [M80](milestones/milestone-80.md) |
| 81 | Package tables and functions passed to other functions, as in `strings.TrimSpace` | [M81](milestones/milestone-81.md) |
| 82 | Number parsing with `strconv`, and errors of the program's own types | [M82](milestones/milestone-82.md) |
| 83 | Structs lent to another function, also as an interface | [M83](milestones/milestone-83.md) |
| 84 | Optional numbers, Booleans and strings behind pointers | [M84](milestones/milestone-84.md) |
| 85 | Loops that return or keep a struct or a pointer | [M85](milestones/milestone-85.md) |
| 90 | Searches for a longer text in a string | [M90](milestones/milestone-90.md) |
| 91 | Numbers as text, trimmed texts and panics with a formatted message | [M91](milestones/milestone-91.md) |
| 92 | Texts from `fmt.Sprintf` | [M92](milestones/milestone-92.md) |
| 93 | Interface values, type assertions and type switches | [M93](milestones/milestone-93.md) |
| 94 | Functions passed as values, such as options and methods | [M94](milestones/milestone-94.md) |
| 95 | Writes to elements of a slice that a struct holds | [M95](milestones/milestone-95.md) |
| 96 | Method calls on interfaces with a complete list of types | [M96](milestones/milestone-96.md) |
| 97 | Pointer methods on a struct in a field of another struct | [M97](milestones/milestone-97.md) |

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
