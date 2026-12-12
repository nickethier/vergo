#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d ./check.XXXXXX)
trap 'rm -rf "$work"' EXIT
go version
lean --version
sha256sum ../../fixtures/cases.go Contract.lean Semantics.lean oracle.go
(cd ../../fixtures && go run ../results/C/oracle.go)
export LEAN_PATH="$work"
lean -o "$work/Contract.olean" Contract.lean
lean Semantics.lean > "$work/axioms" || { cat "$work/axioms"; exit 1; }
cat "$work/axioms"
if grep -Eq 'sorryAx|ofReduceBool|warning:' "$work/axioms"; then exit 1; fi
if [ "${1:-}" = "--time" ]; then
  python3 timings.py "$work"
fi
