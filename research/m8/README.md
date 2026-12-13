# Replaying the header updates

Use the [Milestone 8 plan](../../docs/milestone-8.md) for the proof scope and release criteria. The Vergo implementation branch is `feature/writable-receivers`. The bbolt benchmark branch is `vergo/header-updates`. Start from the Vergo checkout with Go 1.26.12, Lean 4.22.0 and Python 3.9 or later. Both Linux widths must be executable.

```sh
set -eu
trial=$(mktemp -d)
bbolt=$(cd ../bbolt && pwd)
go build -o "$trial/vergo" ./cmd/vergo
go test -count=1 -run 'TestWritableReceiver' ./internal/core ./cmd/vergo
(
  cd "$bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  "$trial/vergo" verify --json > "$trial/verify.json"
  "$trial/vergo" status --json > "$trial/status.json"
)
python3 -B research/m8/challenge.py "$trial/vergo" "$bbolt"
```

The challenge works in disposable copies. It reuses the M7 replay helpers to check stale receipts, validate each altered translation separately and match the failed proof to the same IR digest. It expects the equivalent increment to pass. Adding two, clearing the root and writing the count instead of the flags must each fail both native tests and the original proof on both widths.

The store log records the field index and already resolved expression for each update. Validation reconstructs the final record from those expressions. The interpreter and generated Lean model use the final record. Correct resolution of Go loads to the appropriate version of a field remains a trusted extraction step. The snapshot tests exercise reads between writes, earlier values held across stores, swaps and wraparound.
