# Testing and CI Strategy

Vergo's test suite is organized into four tiers so day-to-day milestone work does not depend on expanding external repositories like `bbolt` and PR feedback stays fast across supported Go releases.

## Supported Go Releases

Vergo supports the **two latest major Go releases** (`N-1` and `N`), currently **Go 1.26.12** and **Go 1.27.5**.

- `go.mod` targets `N-1` (`go 1.26.0`).
- Test fixtures generate their `go.mod` files through `internal/testutil.GoMod` rather than hardcoding Go versions across test files.
- `internal/core/zone.go` verifies `net/netip` sentinel handles (`z0`, `z4`, `z6noz`) structurally from SSA rather than pinning a single stdlib file hash.
- When a new Go major release ships, bump `internal/testutil.MinGoVersion`, `go.mod`, and the CI matrix together.

## Test Tiers

### Tier 1 — Fast Compiler & Semantics (No Lean)

Runs on **both** `1.26.12` and `1.27.5` on every PR (`fast` job in `.github/workflows/verify.yml`):

```sh
go mod verify
go vet ./...
go test -count=1 ./...   # without lean in PATH
```

Covers SSA lowering, validation, effect classification, render-plan derivation, blocker diagnostics (`TestConformance/*/scan`), native Go vs. IR evaluator differential tests (`linux/amd64` and `linux/386`), and CLI/evidence workflows.

### Tier 2 — Core Lean Verification & Capability Conformance

Runs on **both** `1.26.12` and `1.27.5` on every PR (`core` job in `.github/workflows/verify.yml`):

```sh
go run ./cmd/vergo verify
go test -count=1 ./...   # with lean in PATH
```

Includes Vergo self-verification, core Lean agreement tests, and the **Capability Conformance Suite** (`TestConformance` in `cmd/vergo/conformance_test.go`).

### Tier 3 — Differential Matrix & Fuzzing

- Seed corpora for `FuzzIntegerEvalDifferential` and `FuzzLoadValidateRender` (`internal/core/fuzz_test.go`) run on every `go test`.
- Continuous fuzzing (`-fuzztime=30s` per target) runs in `.github/workflows/nightly.yml`.

```sh
go test ./internal/core -run=^$ -fuzz=^FuzzIntegerEvalDifferential$ -fuzztime=30s
go test ./internal/core -run=^$ -fuzz=^FuzzLoadValidateRender$ -fuzztime=30s
```

### Tier 4 — Live Stdlib Proofs & Real-World Corpus

- **Live stdlib proofs** (`slices`, `cmp`, `math/bits`, `net/netip`, `image`, `unicode`, `encoding/binary`, `internal/stringslite`) are tagged `//go:build stdlib` in `cmd/vergo/`.
  - PR-blocking on **latest Go (`1.27.5`)** in `.github/workflows/verify.yml` (`stdlib` job).
  - Nightly on **Go `1.26.12`** in `.github/workflows/nightly.yml` (`stdlib-n-minus-1` job).
  - Local full replay: `sh scripts/verify.sh` (passes `-tags=stdlib`).
- **Frozen `bbolt` benchmark** (57 targets / 114 checks), **historical M3/M6 replays**, and a **Go `tip` canary** (allow-failure) run in `.github/workflows/nightly.yml` (and on-demand via `workflow_dispatch`).

## Adding a Capability Conformance Suite (Milestones 12–22)

Each milestone should add a self-contained directory under `testdata/conformance/<milestone>_<capability>/`:

```text
testdata/conformance/m12_conditional_mutation/
  go.mod          # module example.org/vergo/conformance/m12, go 1.26
  vergo.yaml      # platforms: [linux/amd64, linux/386], targets + contracts/proofs
  suite.yaml      # expected candidates, expected blockers, and mutation challenges
  *.go            # positive probes and negative/blocker probes
  verify/*.lean   # frozen contracts and Lean proofs
```

`TestConformance` automatically discovers every `testdata/conformance/*/suite.yaml` and checks:

1. **`scan` (no Lean required):** every listed candidate is discovered and every listed blocker fails closed with the expected code on both `linux/386` and `linux/amd64`.
2. **`verify` + `status` (Lean):** every target in `vergo.yaml` validates translation, proves its contract, and records fresh evidence on both platforms.
3. **`challenges` (Lean):** each native Go witness passes on the original and fails on the mutation on `386` and `amd64`, marks receipts `stale`, validates translation on the mutant, and fails the frozen contract proof.
