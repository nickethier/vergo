# Replay the Pgids checks

From Vergo with Go 1.26.12, Lean 4.22.0 and the bbolt vergo/pgids branch in an adjacent checkout, run the following commands. Native challenges require Linux 386 and amd64 execution support.

```sh
set -eu
trial=$(mktemp -d)
bbolt=$(cd ../bbolt && pwd)
go build -o "$trial/vergo" ./cmd/vergo
go test -count=1 ./internal/core -run 'TestNamedSlice|TestDirectStoreBoundary'
(cd "$bbolt" && "$trial/vergo" verify pgids-len pgids-less pgids-swap)
python3 -B research/m10/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m10/baseline.py "$bbolt"
python3 -B research/m10/challenge.py "$trial/vergo" "$bbolt"
python3 -B research/m10/reuse.py "$trial/vergo" "$bbolt"
```

Composition checks fresh receipts before proving that a swap preserves length, a second swap restores every element and comparison reverses. The reuse trial adds temporary targets for internal/freelist. The [release plan](../../docs/milestone-10.md) covers the separate full regression run.
