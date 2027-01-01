# Replay the bbolt metadata benchmark
Historical, not current behavior.

Use the checkout containing these scripts and [bbolt c33682e](https://github.com/nickethier/bbolt/tree/c33682e3617ffeebc908dbb135c05e7168a14f34) in adjacent directories. [Vergo 3b5d230](https://github.com/nickethier/vergo/tree/3b5d230fbb58082ec3dada55129f8d4c3170b7b6) pins the implementation and native comparison tests. Start in Vergo with Go 1.26.12, Lean 4.22.0, Python 3.9 or later, and execution support for Linux amd64 and 386.

```sh
set -eu
trial=$(mktemp -d)
bbolt=$(cd ../bbolt && pwd)
go build -o "$trial/vergo" ./cmd/vergo
go test -count=1 -run 'Receiver|TestMetadataOracle' ./internal/core ./cmd/vergo
(
  cd "$bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/scan-$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  go vet ./internal/common
  "$trial/vergo" verify --json --full > "$trial/verify.json"
  "$trial/vergo" status --json --full > "$trial/status.json"
)
python3 -B research/m9/matrix.py "$trial"
python3 -B research/m8/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m9/compose.py "$trial/vergo" "$bbolt"
python3 -B research/m9/challenge.py "$trial/vergo" "$bbolt"
python3 -B research/m9/schema_challenge.py "$trial/vergo" "$bbolt"
python3 -B research/m9/getter_challenge.py "$trial/vergo" "$bbolt"
```

The [matrix](../../../../research/m9/matrix.py) compares candidate sets, proofs and receipts. The [M8 pins](../../../../research/m9/m8-models.json) come from the 68 successful Model module checks at Vergo 00c29f8 and bbolt df21293. The digests were recorded again when generated Lean took the Go parameter names. A build of that change with the names turned off reproduced every earlier digest, so only binder names differ. Keep the same binary and environment throughout the replay.

The [composition replay](../../../../research/m9/composition.lean) uses eight generated models and their checked proofs. It shares byte-identical nested declarations in dependency order. The [challenge](../../../../research/m9/challenge.py) copies the benchmark, keeps contracts and proofs fixed and checks a negated equality, an incorrect sentinel, a double increment and a root update that clears the checksum. It checks native witnesses, stale evidence, independent translation agreement and failure of the original properties.

For the pre-implementation native baseline alone, run `sh research/m9/baseline.sh ../bbolt`. See the [plan](../../milestones/milestone-9.md) for the additional release checks.

The [schema check](../../../../research/m9/schema_challenge.py) compares the declarations emitted for a standalone constructor and a nested replacement. It swaps the two 64-bit fields in one declaration and requires rejection. The [getter challenge](../../../../research/m9/getter_challenge.py) changes Freelist in a disposable copy and reruns the dependent theorem after deliberately accepting the incorrect getter in its individual contract.

## Release regression

Use the pinned M8 checkout for the earlier matrix. Its 68-check limit applies only to that manifest. Run the following in the same shell as the metadata benchmark. The additional checkout needs the source history for the M7 challenge.

```sh
set -eu
old="$trial/m8-bbolt"
git -C "$bbolt" worktree add --detach "$old" df21293a368e900f0b81c0774791535510561da8
mkdir "$trial/m8"
(
  cd "$old"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$trial/vergo" scan --json ./... > "$trial/m8/scan-$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  go vet ./internal/common
  "$trial/vergo" verify --json --full > "$trial/m8/verify.json"
  "$trial/vergo" status --json --full > "$trial/m8/status.json"
)
python3 -B research/m8/matrix.py "$trial/m8"
python3 -B research/m8/compose.py "$trial/vergo" "$old"
python3 -B research/m8/getter_challenge.py "$trial/vergo" "$old"
python3 -B research/m8/challenge.py "$trial/vergo" "$old"
python3 -B research/m7/challenge.py "$trial/vergo" --bbolt "$old"
git -C "$bbolt" worktree remove "$old"
python3 -B research/m6/compare.py "$trial/vergo"
python3 -B research/m3/replay.py
sh scripts/verify.sh
```
