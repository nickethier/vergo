#!/bin/sh
# Require a real prover for the full suite, even on machines where go test
# would skip Lean-backed tests.
set -eu
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
go version
lean --version | grep -F 'version 4.22.0,'
go mod verify
go vet ./... ./pkg/...
# Check the reviewed properties in the root vergo.yaml on both Linux widths.
go run ./cmd/vergo verify
# Check the proofs about Go's library.
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
go build -o "$bin/vergo" ./cmd/vergo
sh scripts/verify-stdlib.sh "$bin/vergo"
# The CLI package replays sorting and its mutations before the record and Unicode proofs.
# A loaded two-width run can take more than 30 minutes.
# The first test that runs Apalache downloads it, and two downloads break each other.
go test -p 1 -tags=stdlib -count=1 -timeout="${VERGO_TEST_TIMEOUT:-60m}" ./... ./pkg/...
