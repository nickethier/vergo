# Vergo

Vergo checks Go function properties with Lean 4. It extracts typed SSA from a Go package, emits an executable Lean model and checks a separately reviewed contract and proof. Re-run the same proof when the Go code changes.

Byte loops and inline slice searches can also prove agreement between the generated model and an interpreter for the extracted loop. This gives two distinct answers. Did translation preserve the loop's behavior? Does that behavior satisfy the contract?

[Roadmap and standard-library proof targets](docs/roadmap.md) · [Phase 2 guarantees and limits](docs/phase-2.md) · [Scalar guide](docs/phase-1.md) · [Research findings](research/findings.md)

## Verify a loop

Use Go 1.26.12 and Lean 4.22.0 with Std on PATH. The repository includes a toolchain pin for elan. From the repository root run

```sh
go build -o ./vergo ./cmd/vergo
./vergo validate -profile byte-loop -pkg ./examples/sum -func Sum8
./vergo check -profile byte-loop -pkg ./examples/sum -func Sum8 \
  -contract examples/sum/Sum8.json -proof examples/sum/Sum8.proof
```

The first result is `translation_validated`. The second is `model_proved`. [Sum8](examples/sum/sum.go) adds the integers from zero through n−1. The [proof](examples/sum/Sum8.proof) covers all 256 byte inputs and includes termination. At n=24, the mathematical sum is 276 and the byte result is 20.

To see the distinction, validate a deliberately incorrect loop. Its translation is faithful even though it drops the final addition.

```sh
./vergo validate -profile byte-loop \
  -pkg ./internal/transition/testdata/bytecases -func DropLast
```

At n=2 this function returns zero instead of one. Applying the Sum8 proof to it fails. A failed proof alone is inconclusive.

## Verify Go’s slices.Index

Use the installed Go source directly. Vergo specializes the range scan to `[]uint64` and a `uint64` key.

```sh
./vergo validate -profile slice-index -pkg slices -func Index
./vergo check -profile slice-index -pkg slices -func Index -proof examples/slices/Index.proof
```

The [proof](examples/slices/Index.proof) covers every representable slice length, without a sortedness requirement. For `[9, 3, 9]`, searching for 9 returns 0. Searching for 4 returns −1. The model distinguishes a successful miss from a failed read or an exhausted step budget. See [how Vergo recognizes this loop](docs/phase-2.md#standard-library-slice-search).

## Verify binary search and its helper

```sh
./vergo validate -profile lower-bound -pkg ./examples/search -func LowerBound
./vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBound -proof examples/search/LowerBound.proof
./vergo check -profile lower-bound -pkg ./examples/search \
  -func LowerBoundHelper -proof examples/search/LowerBoundHelper.proof \
  -helper-proof examples/search/Midpoint.proof
```

Both versions return the first index whose value is at least the key, or the slice length. For `[1, 3, 3, 9]` and key `3` the result is **1**. The [second version](examples/search/helper.go) calls a pure midpoint helper. Vergo extracts its body, checks a midpoint lemma and uses the lemma in the caller proof. A missing helper proof blocks the check.

## Catch an overflow

```sh
./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615
```

The second command returns `model_refuted`. The machine sum wraps to 89 and passes a capacity check against 100. Lean verifies that the mathematical sum exceeds capacity.

## Choose a profile

| Profile | Go domain | Contract | Additional command |
|---|---|---|---|
| `scalar` (default) | Acyclic uint64 and bool functions | [JSON](examples/scalars) over the outcome | `witness` checks a supplied counterexample |
| `byte-loop` | Single loop with uint8 state and a 256-visit bound | [JSON](examples/sum) over a successful return | `validate` checks translation alone |
| `slice-index` | Read-only range scan over uint64 elements | First match or −1 | Supports the SSA shape of `slices.Index` |
| `lower-bound` | Two indices over a read-only uint64 slice, optional midpoint helper | Built-in sorted partition and successful return | Use `-helper-proof` for a composed call |

All profiles support `extract` for JSON IR, `emit` for Lean source and `check` for checking supplied proof tactics. Read both action and status in automation. A successfully verified counterexample exits zero. Unsupported inputs and unresolved checks exit nonzero.

## Trust and replay

The Go frontend, conversion to IR, contract and Lean checking environment remain trusted. Byte-loop and inline slice agreement starts at the IR represented as Lean data. Extraction, range normalization, specialization, quotation and interpreter definitions remain trusted. Scalar functions and calls to the midpoint helper still trust model generation. Vergo does not certify compiled binaries. Treat contract and proof inputs as executable code and use a stable checkout.

Run `sh scripts/verify.sh` to require Lean, verify dependencies, run vet and rerun tests without cached results. Plain `go test ./...` skips Lean-backed tests when the prover is absent.

[Original research plan](research/Go-Lean-research-plan.md) · [Prototype reports](research/results)
