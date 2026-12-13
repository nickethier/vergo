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
# Check the reviewed properties in the root vergo.yaml on both Linux widths.
go run ./cmd/vergo verify
# The Lean-backed sorting matrix can exceed the default timeout under parallel load.
go test -count=1 -timeout=30m ./...
