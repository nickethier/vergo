#!/bin/sh
# Check every proof about Go's library in stdlib/, for the active Go release and
# several targets at a time.
# Usage: verify-stdlib.sh path/to/vergo [targets at a time]
set -eu
vergo=$(realpath "$1")
jobs=${2:-$(getconf _NPROCESSORS_ONLN)}
cd "$(dirname "$0")/../stdlib"
go version
logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
export vergo logs
# These take a minute or more, so they start first. Every other target takes seconds.
{
  echo slices-sort
  echo slices-sort-func
  echo slices-sort-stable-func
  echo strings-index
  echo netip-parse-addr
  echo fmt-number
  echo sha256-sums
  sed -n 's/^  - name: //p' vergo.yaml | grep -vx -e slices-sort -e slices-sort-func -e slices-sort-stable-func -e strings-index -e netip-parse-addr -e fmt-number -e sha256-sums
} | xargs -P "$jobs" -I{} sh -c '
  start=$(date +%s)
  if "$vergo" verify "$1" >"$logs/$1" 2>&1; then result=ok; else result=FAIL; fi
  echo "$result $1 $(($(date +%s) - start))s"
  if [ "$result" = FAIL ]; then cat "$logs/$1"; exit 1; fi
' sh {}
# Require a current receipt for every target in the manifest.
"$vergo" status >"$logs/status" 2>&1 || { cat "$logs/status"; exit 1; }
tail -n 2 "$logs/status"
