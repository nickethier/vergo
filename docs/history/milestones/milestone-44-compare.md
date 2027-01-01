# Milestone 44 — strings.Compare
Historical, not current behavior.

**Since milestone 127,** Vergo assumes the documented result of `strings.Compare` and reports that by name. The regression test below now compares this model with Go. The rest of this page describes the state of milestone 44.

**Blocked at assembly.** On linux/386 and linux/amd64, both go1.26.12 and go1.27.5 select the same two Go wrappers. The [regression test](../../../internal/core/compare44_test.go) loads the installed `strings.Compare` directly and requires rejection along the following call path.

1. `strings/compare.go:16` returns `bytealg.CompareString(a, b)`.
2. `internal/bytealg/compare_native.go:15` returns `abigen_runtime_cmpstring(a, b)`.
3. The bodyless declaration links to `runtime.cmpstring` via `//go:linkname`. Its implementation lives in the architecture-specific assembly file below. Lowering reports `internal/bytealg.abigen_runtime_cmpstring: missing SSA body`.

There is no target IR, translation agreement theorem or algorithm proof. Verifying this path requires evidence connecting the selected assembly and ABI to bytewise comparison. The test adds no trusted lowering rule.

## Differential results

The [native test](../../../internal/core/testdata/compare44/native_test.go) compares `strings.Compare` with `cmp.Compare[string]` on each architecture. The latter is a separate installed implementation using Go comparison operators. Only that reference goes through fresh IR, JSON-restored IR, executable Lean and quoted Lean. All four paths matched the native target on 10 pairs per architecture per release, including empty strings, embedded zeros, malformed UTF-8, unsigned byte order and a shared 32-byte prefix. These observations cannot establish equivalence for all inputs.

The following files under `go env GOROOT`'s `src` directory had identical SHA-256 digests across the two releases.

| Source | SHA-256 |
|---|---|
| strings/compare.go | `af4e0fa7dfe63018d9808f89a4c511eeb8d773bd6f3b030f1c9592a1e0de7a85` |
| internal/bytealg/compare_native.go | `a5de9fede104ba03d3c627fbb837ff870896d8a730359056c5e870147ea47023` |
| internal/bytealg/compare_386.s | `6fb682c7c530a91a7162dc53cfd574563b586ce6fdf88cf061a65925738ea34d` |
| internal/bytealg/compare_amd64.s | `9e9482d340d3ff9a4b2aae6350fe02e80938d2cffea2ddf7f209d9c77ea93c15` |
| cmp/cmp.go | `9d8e18366a1a20d2a1981b7f6a0fe53362e801d9ca20eeee56d65536124dd91b` |

## Replay

Run once per Go release with Lean 4.22.0 on PATH and support for executing both Linux binaries. The Go-only tier skips Lean probes when Lean is unavailable.

```sh
go version
lean --version
go test -count=1 ./internal/core -run '^TestStdlibStringsCompare$' -v
```
