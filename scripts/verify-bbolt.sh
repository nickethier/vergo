#!/bin/sh
# Run from the Vergo root with a clean benchmark checkout.
set -eu
vergo=$(realpath "$1")
bbolt=$(realpath "$2")
test "$(git -C "$bbolt" rev-parse HEAD)" = 114132b82d35d8eefcf733ddfb20cc4989bbbe95
# CI puts the benchmark below this repository, whose go.work does not list it.
export GOWORK=off
trial=$(mktemp -d)
trap 'rm -rf "$trial"' EXIT
(
  cd "$bbolt"
  for arch in amd64 386; do
    GOOS=linux GOARCH="$arch" "$vergo" scan --json ./... > "$trial/scan-$arch.json"
    GOOS=linux GOARCH="$arch" go test -count=1 ./internal/common
  done
  go vet ./internal/common
  "$vergo" verify --json --full > "$trial/verify.json"
  "$vergo" status --json --full > "$trial/status.json"
)
python3 -B research/m10/matrix.py "$trial"
python3 -B research/m10/compose.py "$vergo" "$bbolt"
python3 -B research/m10/baseline.py "$bbolt"
python3 -B research/m10/challenge.py "$vergo" "$bbolt"
python3 -B research/m10/reuse.py "$vergo" "$bbolt"
