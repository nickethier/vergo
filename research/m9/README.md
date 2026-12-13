# Metadata proof pilot

Use the Vergo branch `feature/nested-receivers` and the bbolt fork branch `vergo/meta-headers` in adjacent directories. Start in Vergo with Go 1.26.12, Lean 4.22.0, Python 3.9 or later, and execution support for Linux amd64 and 386.

```sh
set -eu
trial=$(mktemp -d)
bbolt=$(cd ../bbolt && pwd)
go build -o "$trial/vergo" ./cmd/vergo
go test -count=1 -run Receiver ./internal/core ./cmd/vergo
(
  cd "$bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  go vet ./internal/common
  "$trial/vergo" verify --json > "$trial/verify.json"
  "$trial/vergo" status --json > "$trial/status.json"
)
python3 -B research/m9/matrix.py "$trial"
python3 -B research/m8/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m9/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m9/challenge.py "$trial/vergo" "$bbolt"
```

The [matrix](matrix.py) compares candidate sets, proofs and receipts. The [M8 pins](m8-models.json) come from the 68 successful Model module checks at Vergo 00c29f8 and bbolt df21293. Keep the same binary and environment throughout the replay.

The [composition replay](composition.lean) uses eight generated models and their checked proofs. It shares byte-identical nested declarations in dependency order. The [challenge](challenge.py) copies the benchmark, keeps contracts and proofs fixed and checks a negated equality, an incorrect sentinel, a double increment and a root update that clears the checksum. It checks native witnesses, stale evidence, independent translation agreement and failure of the original properties.

For the pre-implementation native baseline alone, run `sh research/m9/baseline.sh ../bbolt`. See the [plan](../../docs/milestone-9.md) for the additional release checks.
