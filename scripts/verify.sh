#!/bin/sh
# Require a real prover for the full suite, even on machines where go test
# would skip Lean-backed tests.
set -eu
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
go version
lean --version | grep -F 'version 4.22.0,'
go mod verify
go vet ./...
go -C pkg vet ./...
go -C examples/distributed vet ./...
# Check the reviewed properties in the root vergo.yaml on both Linux widths.
go run ./cmd/vergo verify
# Check the proofs about Go's library.
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
go build -o "$bin/vergo" ./cmd/vergo
(cd examples/distributed && "$bin/vergo" verify)
sh scripts/verify-stdlib.sh "$bin/vergo"
# The CLI package replays sorting and its mutations before the record and Unicode proofs.
# A loaded two-width run can take more than 30 minutes.
# The CLI, Quint runner and issuer witness tests share the local Apalache port.
go test -p 1 -tags=stdlib -count=1 -timeout="${VERGO_TEST_TIMEOUT:-60m}" ./...
go -C pkg test -p 1 -count=1 ./...
go -C examples/distributed test -p 1 -count=1 -timeout="${VERGO_TEST_TIMEOUT:-60m}" ./...
