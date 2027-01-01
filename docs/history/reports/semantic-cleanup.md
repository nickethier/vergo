# Semantic path inventory
Historical, not current behavior.

[Issue #74](https://github.com/nickethier/vergo/issues/74) follows the [consolidation design](../merged/consolidation.md). The baseline is `69a0694`. Each row names the former callers and the checks that would catch a change in meaning. The core tests live in [internal/core](../../../internal/core), with heap replay in [internal/conform](../../../internal/conform) and receipt tests in [cmd/vergo](../../../cmd/vergo).

| Former callers and duplicated decisions | Replacement | Retained or added checks |
|---|---|---|
| Discovery, scan, contract authoring, model assumptions and receipt validation listed the same seven conditions. | Project the program and recorded interface separately to `BoundaryDomain`. One ordered rule list supplies the texts and historical keys. Validate the union across roots, including absent keys. | `TestBoundaryAssumptionUnion`, `TestMapOrderEvidence`, `TestMemoryPairEvidence`, `TestTripleEvidence`, `TestRecordStoreEvidence`, `TestUnwindEvidence` |
| Heap planning and native adapters sliced input and result arrays around identity words and snapshots. Writer and memory validation repeated positions. | Signature roles separate snapshots, scalar arguments, ordinary results and observable writes. `SnapshotSignature` exposes the validated heap view. A trailing uintptr remains a scalar. | `TestSnapshotSignature`, `TestHeapTripleSignature`, `TestHeapUpdateIntegration`, `TestPlanCallResultSignature` |
| Map lowering kept a two-element store and passed dummy arguments through composition. Reader calls and loop entry repeated record projection. | `walkSnapshots` shares identity dispatch, initial and loop bindings and state projection. Map lookup, key presence and nil-write semantics stay in the map lowering. A unary map retains its padded external pair. | `TestSingleMapReader`, `TestMapBranchComposition`, `TestReaderOracle`, `TestMapsOracle`, `TestFailureOracle`, `TestRecordCallState` |
| Profile compatibility and index selection maintained parallel lists. Guard emitters repeated bound decisions. Machine arithmetic repeated typed signed operations. | `contractProjection` selects the admissible proof surface. `indexBound` classifies representability obligations once. Executable and quoted emitters still construct their own terms. The evaluator takes no profile. | `TestIndexProjectionOverflow`, `TestIntArithmeticInvariant`, `TestIndexContractGuards`, `TestMachineIntComposition`, `TestControlAgreementMutants` |
| Top-level rendering enabled integer instructions only at the root. Runtime support selection inspected some immediate callees. | `planUnit` selects instructions for each eligible scalar leaf and collects support from descendants. Ordinary and machine rendering emit each required declaration once. | `TestIntegerHelperCompatibility`, `TestSignedPlanPreservesMixedHelperABI`, `TestIntegerMatrix`, `TestIntegerInstructionMutations`, `TestCallFrames` |

## Boundaries retained

Historical pair and triple flags, receipt keys, unwind tuples and named theorem interfaces remain observable. `TestCapabilityWireCompatibility` pins all eleven wire tags on both widths. The old arithmetic quotation remains available as a test witness for migrated instructions and as the renderer for operations outside their domain. The helper proof compares old and new quotations for every input of `Mixed`, `ExistingHomogeneous` and `Divide`, including zero divisors. The mixed signed helper test pins both the historical and current source digests. `Ascending3` checks that a graph without those instructions needs no extra support.

## Measurement

Run from the repository root with Go 1.26.12 and Lean 4.22.0 on PATH. For the baseline, copy only [consolidation_test.go](../../../internal/core/consolidation_test.go) into the same package in a clean checkout of `69a0694`.

```sh
GOMAXPROCS=2 LEAN_NUM_THREADS=1 go test ./internal/core -run '^$' -bench '^BenchmarkConsolidation$' -benchtime=3x -count=1 -v
```

Inventory loads all targets in `testdata/conformance/*/vergo.yaml` for each Linux width. The digest covers ordered target names, serialized IR, public render interfaces and model assumptions. Source bytes count each standalone model with its own prelude. The timed inventory decodes JSON, renders and checks byte equality with the fresh model for each target. Extraction is outside the timer.

The Lean sample sums separate clean checks of Inline, Direct, Callback, Mixed, Inspect and Select. It covers direct calls, callbacks, nested arithmetic, map reads and three-root state. It includes process startup and the agreement audit. The baseline and candidate ran concurrently on the same host, with three iterations per case. The table reports mean wall time per iteration. Other tests shared that host, so these timings are sensitive to scheduling. CI separately exercises historical replays, the frozen external corpus and proof obligations.

| Linux target | Rendered and restored | Standalone Lean bytes | Decode and render all | Six Lean checks |
|---|---:|---:|---:|---:|
| 386 baseline | 109/109 | 909,902 | 188.6 ms | 21.30 s |
| 386 cleanup | 109/109 | 917,886 | 187.0 ms | 24.79 s |
| amd64 baseline | 109/109 | 911,199 | 142.0 ms | 21.57 s |
| amd64 cleanup | 109/109 | 919,183 | 206.7 ms | 24.55 s |

The aggregate digest matched before and after on each width.

- 386 `6d01f21279861efb490ae70283b2ae5ee47fe7f8b95aefc5451e164329085392`
- amd64 `423bc351c915b3f7a3daf3731580226155bf1859464325f30259d223d3ea7ec8`

Generated source grew by 7,984 bytes per width (0.88%). In the separate six-model sample, Direct and Callback each grew by 3,960 bytes and Mixed grew by 3,956 bytes. Each now includes the integer runtime once. Inline, Inspect and Select retained their prior sizes. The sample took about 3 to 3.5 seconds longer per width. This measures the cost of checking standalone modules under load. The sample and the inventory cover different sets of functions, so the sample timing cannot be extrapolated to the whole corpus.
