# Replaying the header updates
Historical, not current behavior.

Use the [Milestone 8 plan](../../milestones/milestone-8.md) for the proof scope and release criteria. Use the [pinned bbolt checkout](https://github.com/nickethier/bbolt/tree/df21293a368e900f0b81c0774791535510561da8) next to this repository. The [Vergo implementation](https://github.com/nickethier/vergo/tree/d3c0e29d63907a4c45c7bc07bc8e02e7441e8ce5) is pinned for comparison. Run the commands below in the checkout containing these replay scripts. Start from the Vergo checkout with Go 1.26.12, Lean 4.22.0 and Python 3.9 or later. Both Linux widths must be executable.

```sh
set -eu
trial=$(mktemp -d)
bbolt=$(cd ../bbolt && pwd)
go build -o "$trial/vergo" ./cmd/vergo
go test -count=1 -run 'TestWritableReceiver|TestUpdateOracle' ./internal/core ./cmd/vergo
(
  cd "$bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  go vet ./internal/common
  "$trial/vergo" verify --json --full > "$trial/verify.json"
  "$trial/vergo" status --json --full > "$trial/status.json"
)
python3 -B research/m8/matrix.py "$trial"
python3 -B research/m8/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m8/getter_challenge.py "$trial/vergo" "$bbolt"
python3 -B research/m8/challenge.py "$trial/vergo" "$bbolt"
```

[Matrix checks](../../../../research/m8/matrix.py) compare the two scan results, the manifest checks and current receipts by package, selector and platform. [M7 model pins](../../../../research/m8/m7-models.json) record the Model module SHA-256 values from the 40 successful Milestone 7 checks at Vergo a287736 and bbolt 4a91bbc. The digests were recorded again when generated Lean took the Go parameter names. A build of that change with the names turned off reproduced every earlier digest, so only binder names differ.

[Composition](../../../../research/m8/compose.py) requires current receipts for all nine participating functions. Keep the same binary, Go configuration and Lean toolchain throughout. The script re-extracts each model and checks the IR, interface, module, contract and proof hashes. It shares identical record declarations and interpreter definitions, isolates the methods in namespaces, then compiles [three corollaries](../../../../research/m8/composition.lean) and checks their axioms in a separate process. Only run reviewed Lean inputs.

The [getter challenge](../../../../research/m8/getter_challenge.py) establishes fresh receipts inside a disposable copy, changes RootPage, and requires stale evidence and a failed proof. It then deliberately changes the getter contract to accept the defect. Even with all individual proofs passing, Lean must reject the original bucket theorem.

The [update challenge](../../../../research/m8/challenge.py) works in disposable copies. It reuses the M7 replay helpers to check stale receipts, validate each altered translation separately and match the failed proof to the same IR digest. It expects the equivalent increment to pass. Adding two, clearing the root and writing the count instead of the flags must each fail both native tests and the original proof on both widths.

The store log records the field index and already resolved expression for each update. Validation reconstructs the final record from those expressions. The interpreter and generated Lean model use the final record. Correct resolution of Go loads to the appropriate version of a field remains a trusted extraction step. The snapshot tests exercise reads between writes, earlier values held across stores, swaps and wraparound.

## Full regression gate

Run these commands from the same Vergo checkout with both Linux widths executable.

```sh
set -eu
sh scripts/verify.sh
python3 -B research/m6/compare.py "$trial/vergo"
python3 -B research/m3/replay.py
python3 -B research/m7/challenge.py "$trial/vergo" --bbolt "$bbolt"
```
