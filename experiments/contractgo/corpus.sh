#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
go version
go build -buildvcs=false -o "$tmp/cg" .
export CGO_ENABLED=0
baseline(){
 go list -a -trimpath -export -f '{{.ImportPath}} {{.Export}}' "$@" std | while read -r pkg file;do
 if [ -n "$file" ];then echo "$pkg $(sha256sum "$file" | cut -d' ' -f1)";fi
 done
}
baseline > stock.sha256
export CONTRACTGO_LOG="$tmp/log"
baseline -toolexec="$tmp/cg tool" > extended.sha256
diff stock.sha256 extended.sha256
test -s stock.sha256
sort "$tmp/log" > inputs.txt
awk '{n+=$2}END{print NR,"compiler invocations,",n,"Go files"}' inputs.txt
echo "$(wc -l <stock.sha256) matching package archives"
