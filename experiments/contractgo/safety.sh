#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
go build -buildvcs=false -o "$tmp/cg" .
probe(){
 local name=$1 want=$2 input=$3
 printf 'package probe\n%s\n' "$input" >"$tmp/$name.go"
 if "$tmp/cg" -check "$tmp/$name.go" "$tmp/$name.o" >"$tmp/log" 2>&1;then
   [[ "$want" == compiled && -s "$tmp/$name.o" ]] || { cat "$tmp/log";exit 1; }
 else
   [[ "$want" != compiled && ! -e "$tmp/$name.o" ]] && grep -Fq "$want" "$tmp/log" || { cat "$tmp/log";exit 1; }
 fi
 echo "$name  $want"
}
probe signed compiled 'func F(s []int,i int) bool { return i>=0 && i<len(s) && s[i]>0 }'
probe premature 'violation: index bounds' 'func F(s []int,i int) bool { return s[i]>0 && i>=0 && i<len(s) }'
probe withinCap compiled 'func F(s []byte) int { return len(s[:cap(s)]) }'
probe lenNotCap 'violation: index bounds' 'func F(s []byte) byte { @requires cap(s)>0; return s[0] }'
probe full 'violation: slice bounds' 'func F(s []int) int { @requires len(s)>0; return len(s[:1:0+len(s)-1]) }'
probe overflow 'violation: slice bounds' 'func F(s []int) int { return len(s[:cap(s)+1]) }'
probe offset compiled 'func F(s []int) int { @requires len(s)>1; t:=s[1:]; @assert t[0]==s[1]; return t[0] }'
probe zeroDiv 'violation: nonzero divisor' 'func F(a,b int) int { return a%b }'
probe divide compiled 'func F(a,b int) int { if b==0 {return 0}; return a/b }'
probe negativeShift 'violation: nonnegative shift' 'func F(a,b int) int { return a>>b }'
probe unsafeSpec 'violation: index bounds' 'func F(a []int) int { @requires a[0]>0; return 0 }'
probe missingPre 'violation: G -> F' 'func F(s []int) int { @requires len(s)>0; return s[0] }
func G(s []int) int {return F(s)}'
probe rebind 'blocked: range bindings' 'func F(s []int) int { for i:=range s { i++; _=s[i] };return 0 }'
probe store 'blocked:' 'func F(s []int) int { s[0]=1;return 0 }'
probe wrongValue 'unproved: point' 'func F(s []int) int { for _,v:=range s { @assert v==0 }; return 0 }'
probe rangeWindow compiled 'func F(s []int) int {if len(s)==0{return 0};for i,v:=range s[1:] { @assert v==s[i+1] };return 0}'
probe noKey compiled 'func F(s []int) int {for range s {continue};return 0}'
