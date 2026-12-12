# Vergo

Vergo checks mathematical properties of acyclic Go functions in Lean. It extracts typed SSA from a Go package, validates the control flow, generates a Lean model and checks a separately written contract and proof. A successful check applies to the model. The Go frontend and translation remain trusted.

## Try it

Use Go 1.26.12 and Lean 4.22.0 with Std on PATH. The repository pins the Lean version for elan. Run from the repository root.

```sh
go build -o ./vergo ./cmd/vergo
./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
```

The result is `model_proved`. For every triple of unsigned 64-bit inputs, the result must equal the Boolean decision of the mathematical inequality `used + requested ≤ capacity`. Change the function name to `FitsRewrite` and use the same contract and proof.

Now check a counterexample against a deliberately defective implementation.

```sh
./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615
```

The result is `model_refuted`. The machine sum wraps to 89. The function accepts the request even though the mathematical sum exceeds 100.

## Inspect and verify

```sh
./vergo extract -pkg ./examples/scalars -func Grant
./vergo emit -pkg ./examples/scalars -func Grant \
  -contract examples/scalars/Grant.json -proof examples/scalars/Grant.proof
sh scripts/verify.sh
```

The verification script requires Lean, checks dependencies, runs vet and reruns the test suite without cached results. Plain `go test ./...` skips Lean-backed tests when Lean is absent.

[Phase 1 scope and evidence](docs/phase-1.md) · [Example contracts and proofs](examples/scalars) · [Original research findings](research/findings.md) · [Research plan](research/Go-Lean-research-plan.md)
