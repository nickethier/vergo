# Milestone 44 — slices.IndexFunc
Historical, not current behavior.

The [M38 wrappers](../../../testdata/conformance/m38_search/probes.go) instantiate the installed generic search on byte slices. The three wrappers exercise a named predicate, a bound method and an immutable capture. The [oracle](../../../internal/core/search_callback_test.go) checks the identity of the inlined loop, its specialization and its predicate before comparing native Go with both IR evaluations and both Lean definitions.

The [first-match proof](milestone-38.md) uses a length bound and a budget of length plus one. Its claim applies to these three predicates. A callback that mutates state, panics or comes from an unknown caller remains outside this proof.

## Revisions and replay

| Go release | SHA-256 of src/slices/slices.go |
|---|---|
| go1.26.12 | `8f2f5990f2189d57e530ddb8bf8224bab3e28e12d5da9f44e6d082c94228adcf` |
| go1.27.5 | `f31f8ff279a51850aa90f3cbf60f06eaf6d5452889e2b015043c91ccb3e5d403` |

Run with each release, Lean 4.22.0 and support for linux/386 and linux/amd64.

```sh
go version
sha256sum "$(go env GOROOT)/src/slices/slices.go"
go test -count=1 ./internal/core -run '^TestSearchCallbackOracle$'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m38_search$'
```

The source hashes identify the files used for this replay. Vergo computes the build digest from the selected package graph, Go version, build context and file hashes on each run. Receipt validation recomputes that digest from the embedded manifest and compares it with the independently collected inputs. This detects inconsistent reports without pinning acceptance to these releases. It assumes a stable checkout and a trusted toolchain.
