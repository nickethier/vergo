#!/bin/sh
# Rewrite the generated coverage pages. CI does this on main after each merge
# (.github/workflows/coverage.yml), so pull requests leave the pages alone.
# Needs Lean on PATH and network access. Takes about an hour.
set -eu
cd "$(dirname "$0")/.."

go test -count=1 ./cmd/vergo -run '^TestLanguageCoverage$' -update-coverage
go run ./internal/modbench -write
# Last, because it fails after writing its page if a settled rule regressed.
go run ./internal/rulebench -write
