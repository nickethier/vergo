#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export GOWORK=off GOOS=linux GOARCH=amd64 CGO_ENABLED=0 GOTOOLCHAIN=local
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir -p "$d/pkg" "$d/a" "$d/b"
cp ../../fixtures/{cases.go,go.mod} "$d/pkg/"
cp probes.go.txt "$d/pkg/probes.go"
go version
go build -buildvcs=false -mod=readonly -o "$d/probe" .
for x in a b; do
  "$d/probe" "$d/pkg" "$d/$x" > "$d/$x/counts.csv" 2> "$d/$x/diagnostics.txt" || { cat "$d/$x/diagnostics.txt"; exit 1; }
done
diff -ru "$d/a" "$d/b"
python3 check.py "$d/a" "$d/pkg/vectors.json" > "$d/a/check.txt"
cat "$d/a/check.txt"
cp differential_test.go.txt "$d/pkg/differential_test.go"
(cd "$d/pkg"; go test -buildvcs=false -count=1 ./...)
(cd "$d/pkg"; go tool compile -d=ssa/build/dump=Fits,ssa/build/dump=AppendRead cases.go)
cp "$d/pkg/"*.dump "$d/a/"
cat "$d/a/counts.csv" "$d/a/diagnostics.txt"
if [ "${1:-}" = "--record" ]; then
  mkdir -p evidence
  cp "$d/a/"{Fits,Sum8,LowerBound,AppendRead,Guard,Swap}.json "$d/a/"*.dump "$d/a/"counts.csv "$d/a/"diagnostics.txt "$d/a/"check.txt evidence/
fi
for f in evidence/*; do diff -u "$f" "$d/a/${f##*/}"; done
