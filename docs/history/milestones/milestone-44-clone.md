# Milestone 44 — maps.Clone
Historical, not current behavior.

**Blocked at interface conversion.** The [regression](../../../internal/core/clone_test.go) loads the installed `maps` package directly. On Go 1.26.12 and 1.27.5, for linux/386 and linux/amd64, both probes stop before IR generation.

| Selector in maps | First diagnostic |
|---|---|
| `Clone[map[bool]uint64,bool,uint64]` | `unsupported map interface conversion: m as any` |
| `clone` | `maps.clone: missing SSA body` |

Bare Clone has three type parameters and no default specialization. The explicit specialization passes constraint checking and the [map boundary](../../../internal/core/maps.go). The [Escape fixture](../../../testdata/conformance/m26_failure/probes.go) now passes discovery for a returned alias.

## Pure Go copy

The [fixture](../../../internal/core/testdata/mapresult/result.go) checks each Boolean key with a comma-ok lookup. The two presence bits distinguish absent entries from present zero or nil values. One or two input maps use the existing two snapshot slots. The payload is uint16, uint64 or an opaque target-width token for *uint64. Zero denotes a nil pointer. A single returned map of the same type carries its contents and a relative origin.

| Origin | Meaning |
|---|---|
| 0 | Nil with an empty snapshot |
| 1 or 2 | First matching live input slot, with its post-state |
| 3 | Fresh map, distinct from both inputs even if a caller token equals 3 |

The tag is local to one call. Only one private object can escape. Allocation must succeed and uses make without a size hint outside loops. Snapshot validation checks nil contents and alias consistency. The [replay](../../../internal/core/map_result_test.go) exercises deletion through aliased and distinct roots, and rejects a forged alias of a nil root.

The [Lean proof](../../../internal/core/testdata/mapresult/proof.lean) establishes the complete copy result, including absent payload normalization. It models a subsequent key replacement and a write to an abstract heap indexed by copied tokens. The [native test](../../../internal/core/testdata/mapresult/native_test.go) performs a real pointer write. Go pointer dereference and runtime cloning remain outside the translated fragment.

## Beyond the signature

In both [Go 1.26.12](https://github.com/golang/go/blob/go1.26.12/src/maps/maps.go#L43-L56) and [Go 1.27.5](https://github.com/golang/go/blob/go1.27.5/src/maps/maps.go#L43-L56), Clone returns nil for nil input. Otherwise it passes the map through an interface to `clone` and asserts the result to M. There is no range loop in this function. The second probe independently checks the bodyless declaration. The linker binds it to `runtime.mapclone` in [1.26.12](https://github.com/golang/go/blob/go1.26.12/src/runtime/map.go#L321-L329) and [1.27.5](https://github.com/golang/go/blob/go1.27.5/src/runtime/map.go#L321-L329). That code uses the runtime interface layout and unsafe pointers to call `internal/runtime/maps.(*Map).Clone`.

No runtime summary or special case for Clone was added. There is no IR, translation agreement or algorithm proof for these probes. The [native tests](../../../testdata/clone/native_test.go) distinguish nil from allocated empty maps, check a present zero and the maximum uint64, and exercise writes in both directions. Returning the input would fail when the clone is updated. A separate named map with pointer values checks that deleting a key leaves the source intact while a pointee update is shared.

## Replay

With each Go release on PATH and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestMapResults|TestReturnedAlias|TestMapsCloneBoundary|TestSpecializedMap|TestMapsValidation|TestMapBranchComposition'
```

Check discovery and the existing failure proofs with Go 1.26.12 and Lean 4.22.0.

```sh
go test -count=1 ./cmd/vergo -run TestConformance/m26
```
