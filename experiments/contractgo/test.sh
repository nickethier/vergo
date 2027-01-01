#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
go version
z3 --version
go build -buildvcs=false -o "$tmp/contractgo" .
ok=0;reject=0
for src in examples/*.goc; do
 name=$(basename "$src" .goc)
 case "$name" in
 ranges|window|ok|bound|bounded|short|zero|exits|scopes|names|loop|individual|nested|callloop|zeroiter) want=compiled;;
 old) "$tmp/contractgo" migrate "$src" > "$tmp/migrated.goc";src="$tmp/migrated.goc";want=compiled;;
 weak) want='unproved: Allocate';;
 unsupported) want="nonzero divisor";;
 empty) want="empty domain";;
 initfail|zeroentry) want='violation: initialization';;
 skip) want='unproved: preservation';;
 rank) want='unproved: strict decrease';;
 early) want='unproved: point';;
 localfail) want='violation: block entry';;
 exitfail) want='violation: block exit return';;
 assertfail) want='violation: point';;
 late|misplaced) want='misplaced';;
 unknown) want='unknown declaration';;
 badcallloop) want='unproved: Count -> Next';;
 leak) want='undefined: i';;
 notbool) want='as bool';;
 malformed) want='expected contract block';;
 badindex|bad|bug|wrap|reversed|zero_exact) want=violation;;
 *) echo "Missing expectation $name";exit 1;;
 esac
 obj="$tmp/$name.o"
 if "$tmp/contractgo" "$src" "$obj" >"$tmp/$name.log" 2>&1; then
    test "$want" = compiled && test -s "$obj" || { cat "$tmp/$name.log";exit 1; }
    ((++ok))
 else
    test "$want" != compiled && test ! -e "$obj" || { cat "$tmp/$name.log";exit 1; }
    ((++reject))
 fi
 cat "$tmp/$name.log"
 grep -q "$want" "$tmp/$name.log"
done
go tool compile -o "$tmp/a.o" examples/ordinary.go
"$tmp/contractgo" examples/ordinary.go "$tmp/b.o"
cmp "$tmp/a.o" "$tmp/b.o"
sed '/@/d' examples/ok.goc > "$tmp/reference.go"
sed '/@contract {/,/^        }/d; /@/d' examples/loop.goc > "$tmp/count.go"
for name in reference count;do go tool compile -o "$tmp/$name.o" "$tmp/$name.go";done
for name in loop individual ok reference count;do
 go tool objdump "$tmp/$name.o" | awk '/^TEXT/{print $2} $2~/^0x/{print $3}' >"$tmp/$name.bytes"
 test -s "$tmp/$name.bytes"
done
diff "$tmp/ok.bytes" "$tmp/reference.bytes"
diff "$tmp/loop.bytes" "$tmp/count.bytes"
diff "$tmp/individual.bytes" "$tmp/count.bytes"
for name in loop individual;do sed -n 's/^.* proved /proved /p' "$tmp/$name.log" >"$tmp/$name.proofs";done
diff "$tmp/loop.proofs" "$tmp/individual.proofs"
echo "$ok accepted, $reject rejected as expected. Ordinary object, obligation lists and instruction checks passed."
