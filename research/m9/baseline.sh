#!/bin/sh
# Replay native witnesses in a disposable archive of the M8 fork.
set -eu
pin=df21293a368e900f0b81c0774791535510561da8
checkout=${1:?supply a local bbolt repository}
trial=$(mktemp -d)
trap 'rm -rf "$trial"' EXIT
git -C "$checkout" archive "$pin" > "$trial/src.tar"
tar -xf "$trial/src.tar" -C "$trial"
cp "$(dirname "$0")/meta_test.go.txt" "$trial/internal/common/vergo_meta_test.go"
cd "$trial"
export GOOS=linux GOWORK=off
src=internal/common/meta.go
cp "$src" original
for arch in amd64 386; do
 export GOARCH=$arch
 cp original "$src"
 go test -count=1 -run '^TestVergoMetaBaseline$' ./internal/common
 for mutation in sentinel increment root; do
 case "$mutation" in
 sentinel) sed 's/m.freelist != PgidNoFreelist$/m.freelist != 0/' original > "$src"; witness='IsFreelistPersisted at 0x0' ;;
 increment) sed 's/m.txid += 1/m.txid += 2/' original > "$src"; witness='IncTxid at 0x0' ;;
 root) sed 's/m.root = b$/m.root = b; m.checksum = 0/' original > "$src"; witness='SetRootBucket at 0x0' ;;
 esac
 if go test -count=1 -run '^TestVergoMetaBaseline$' ./internal/common > result 2>&1; then
 echo "Missed $mutation on $arch" >&2
 exit 1
 fi
 grep -F "$witness" result || { cat result >&2; exit 1; }
 done
done
