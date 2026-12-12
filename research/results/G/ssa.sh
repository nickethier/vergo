#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export GOWORK=off
(cd ../B && go build -buildvcs=false -mod=readonly -o "$tmp/probe" .)
"$tmp/probe" "$PWD/../../fixtures" "$tmp" > "$tmp/counts"
python3 ssa.py "$tmp" > "$tmp/SSA.lean"
cp ../C/Contract.lean ../C/Semantics.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in Contract Semantics; do lean -o "$m.olean" "$m.lean" >/dev/null; done
cat SSA.lean
lean SSA.lean
