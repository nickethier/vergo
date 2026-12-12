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
go test -count=1 ./...
