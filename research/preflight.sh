#!/bin/sh
set -eu
cd "$(dirname "$0")"
go version
go env GOOS GOARCH GOVERSION
lean --version
lake --version
(cd fixtures && go test -count=1 ./...)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Smoke.lean" <<'LEAN'
theorem smoke (n : Nat) : n + 0 = n := by rfl
#print axioms smoke
LEAN
lean "$tmp/Smoke.lean"
