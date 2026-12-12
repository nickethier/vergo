# Vergo

Vergo checks properties of Go functions with Lean 4. It extracts typed SSA from a Go package, generates an executable Lean model, and checks a proof against a separate contract. When the implementation changes, the same contract and proof can run again.

**Phase 2 preview** · The new `lower-bound` profile verifies binary search over a read-only slice. The default `scalar` profile covers acyclic functions over `uint64` and `bool`.

[Binary search proof](examples/search/LowerBound.proof) · [Scalar contracts](examples/scalars) · [Assurance and limitations](docs/phase-2.md) · [Research findings](research/findings.md)

## Verify binary search

Use Go 1.26.12 and Lean 4.22.0 with Std on PATH. The repository includes a toolchain pin for elan. From the repository root run

```sh
go build -o ./vergo ./cmd/vergo
./vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBound -proof examples/search/LowerBound.proof
```

Look for `"status": "model_proved"`. The [Go example](examples/search/search.go) returns the first position whose value is at least the key, or the length if every value is smaller. For `[1, 3, 3, 9]` and key `3`, that position is **1**.

The proof covers every sorted input whose length fits the target Go `int`. It shows that the generated model returns within `len(xs) + 1` loop-header visits, every read is in bounds, and the returned index separates the values below the key from those at or above it. The same proof runs for 32-bit and 64-bit index widths.

Inspect the generated theorem and check it directly in Lean.

```sh
./vergo emit -profile lower-bound -pkg ./examples/search \
  -func LowerBound -proof examples/search/LowerBound.proof > /tmp/Search.lean
lean -DwarningAsError=true /tmp/Search.lean
```

## Catch an overflow

```sh
./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof

./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615
```

The first command checks the safe capacity test for every input. The second confirms a defect in a deliberately broken variant. Its unsigned sum wraps to 89 and passes the capacity check against 100. Lean verifies that the mathematical sum exceeds capacity.

## Choose a profile

| | Default scalar | Lower bound |
|---|---|---|
| Go input | Acyclic function with scalar parameters and one result | One supported two-index loop in `func([]uint64, uint64) int` |
| Contract | Reviewed JSON with a Lean proposition | Built-in sorted partition and successful return |
| Commands | `extract`, `emit`, `check`, `witness` | `extract`, `emit`, `check` |
| Guide | [Phase 1](docs/phase-1.md) | [Phase 2](docs/phase-2.md) |

`extract` prints the validated intermediate representation. `emit` prints the Lean model. `check` checks a supplied proof. `witness` checks one supplied counterexample. A successful witness command exits zero with `model_refuted`. A failed proof is inconclusive. Read the JSON action and status together.

## What to trust

Lean checks a theorem about the generated model. The Go frontend, translation, build selection and contract remain trusted. Vergo does not certify the compiled binary. Review proof inputs as executable code and run against a stable source tree. The CLI emits hashes of the build inputs, model, contract and proof for review.

Run `sh scripts/verify.sh` for dependency checks, vet and the full test suite with Lean required. Plain `go test ./...` can skip Lean-backed tests when the prover is absent.

[Phase 2 work plan](docs/phase-2.md#next-experiments) · [Original research plan](research/Go-Lean-research-plan.md) · [Prototype reports](research/results)
