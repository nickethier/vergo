#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
go build -o "$tmp/extract" extract.go
cp ../C/Contract.lean ../C/Semantics.lean ../D/Loops.lean Goals.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in Contract Semantics Loops; do lean -o "$m.olean" "$m.lean" >/dev/null; done
cp "$root/../../fixtures/cases.go" base
check() {
 ./extract "$1" > Generated.lean || exit 1
 cat Goals.lean >> Generated.lean
 sha256sum Generated.lean
 lean Generated.lean
}
check base
echo '// comment' | cat base - >comment
check comment
sed 's/return u <= c \&\& r <= c-u/if u > c {return false}; return r <= c-u/' base >rewrite
check rewrite
sed 's/return u <= c \&\& r <= c-u/return u+r <= c/' base >overflow
sed 's/ || n > \^uint64(0)-p.B//' base >unguarded
cp Goals.lean original
sed 's/capacity c u r/u.val + r.val < c.val/' original >Goals.lean
reject() {
 if check "$1" >reject.log 2>&1; then echo "unexpected acceptance $1"; exit 1; fi
 grep -Eq "Generated.lean:$3:.*error" reject.log || { cat reject.log; exit 1; }
 echo "rejected $1 ($2)"
}
reject base changed-contract 10
cp original Goals.lean
reject overflow overflow 10
reject unguarded missing-guard 22
sed 's/def capacity (c u r : Word) : Prop := u.val + r.val ≤ c.val/def capacity (c u r : Word) : Prop := u.val + r.val < c.val/' Contract.lean >changed
mv changed Contract.lean
lean -o Contract.olean Contract.lean
if lean -o Semantics.olean Semantics.lean >dependency.log 2>&1; then exit 1; fi
grep -q 'Semantics.lean:.*error' dependency.log
echo 'rejected dependency contract change'
