# Milestone 44 — maps.Clone

**Blocked at the map result.** The [regression](../internal/core/clone_test.go) loads the installed `maps` package directly. On Go 1.26.12 and 1.27.5, for linux/386 and linux/amd64, both probes stop before IR generation.

| Selector in maps | First diagnostic |
|---|---|
| `Clone[map[bool]uint64,bool,uint64]` | `maps.Clone: unsupported map result map[bool]uint64` |
| `clone` | `maps.clone: missing SSA body` |

The explicit specialization passes Go constraint checking. The [map frontend](../internal/core/maps.go) can represent this input and the post-state of its existing map, but currently requires scalar Go results. Returning a map requires describing its identity and contents. Discovery and extraction now identify a map result when the input signature fits the snapshot model. The [Escape fixture](../testdata/conformance/m26_failure/probes.go) checks discovery for a map returned by alias. Bare Clone has three type parameters and no default specialization.

## Beyond the signature

In both [Go 1.26.12](https://github.com/golang/go/blob/go1.26.12/src/maps/maps.go#L43-L56) and [Go 1.27.5](https://github.com/golang/go/blob/go1.27.5/src/maps/maps.go#L43-L56), Clone returns nil for nil input. Otherwise it passes the map through an interface to `clone` and asserts the result to M. There is no range loop in this function. The second probe independently checks the bodyless declaration. The linker binds it to `runtime.mapclone` in [1.26.12](https://github.com/golang/go/blob/go1.26.12/src/runtime/map.go#L321-L329) and [1.27.5](https://github.com/golang/go/blob/go1.27.5/src/runtime/map.go#L321-L329). That code uses the runtime interface layout and unsafe pointers to call `internal/runtime/maps.(*Map).Clone`.

No runtime summary or special case for Clone was added. There is no IR, translation agreement or algorithm proof for these probes. The [native tests](../testdata/clone/native_test.go) distinguish nil from allocated empty maps, check a present zero and the maximum uint64, and exercise writes in both directions. Returning the input would fail when the clone is updated. A separate named map with pointer values checks that deleting a key leaves the source intact while a pointee update is shared.

## Replay

With each Go release on PATH and linux/386 execution available, run

```sh
go test -count=1 ./internal/core -run 'TestMapsCloneBoundary|TestSpecializedMap|TestMapsValidation|TestMapBranchComposition'
```

Check discovery and the existing failure proofs with Go 1.26.12 and Lean 4.22.0.

```sh
go test -count=1 ./cmd/vergo -run TestConformance/m26
```
