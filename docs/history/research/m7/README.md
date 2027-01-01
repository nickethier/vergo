# Reproduce the page-header benchmark
Historical, not current behavior.

Use Go 1.26.12, Lean 4.22.0 and Python 3.9 or later. The host must execute linux/amd64 and linux/386 Go tests natively or through a Go execution wrapper such as `go_linux_386_exec`. The [patch](../../../../research/m7/bbolt.patch) contains a manifest, contracts, proofs, native tests and replay instructions. It leaves production files and module dependencies intact.

From the Vergo repository root run

```sh
set -eu
root=$PWD
trial=$(mktemp -d)
go build -o "$trial/vergo" ./cmd/vergo
git clone https://github.com/nickethier/bbolt.git "$trial/bbolt"
git -C "$trial/bbolt" checkout --detach dd14c152b0da15b6d1568e146295dfdd57906cff
git -C "$trial/bbolt" apply --index "$root/research/m7/bbolt.patch"
(
  cd "$trial/bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/scan-$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  "$trial/vergo" explain page-valid
  "$trial/vergo" verify --json --full > "$trial/verify.json"
  "$trial/vergo" status
)
python3 -B research/m7/challenge.py "$trial/vergo" --bbolt "$trial/bbolt" --evidence-dir "$trial/evidence"
```

The full manifest checks 20 targets per platform. The challenge limits proof replay to the original eight targets and four header getters. It tests a reordered implementation, two faulty implementations and unsupported receiver uses in disposable copies. It expects the bad edits to translate and fail their respective proofs. The negative fixtures must be rejected before model verification.

See [results and limits](../../milestones/milestone-7-results.md). For the independent two-layout translation tests run `go test -count=1 -run '^TestPageOracle$' ./internal/core` in Vergo.
