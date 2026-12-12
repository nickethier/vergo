#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$PWD
mkdir -p .work
cd .work
export GOFLAGS=-buildvcs=false
go version
lean --version
for coord in fooexec/go2lean:v0.1.3 conao3/leanfran-go:v0.17.0; do
  repo=${coord%:*}
  v=${coord#*:}
  test -f "$v.zip" || curl -fsSL "https://proxy.golang.org/github.com/$repo/@v/$v.zip" -o "$v.zip"
done
sha256sum -c <<'SUM'
ebdfe3952ad729a4c06d6b1937ae9f11f0059a026c034917876508fff2a2eb6d  v0.17.0.zip
c6059092ed91fbc24bec4f1c719e681f7edbeb5659010dda2938601f79e03a4b  v0.1.3.zip
SUM
for v in v0.1.3 v0.17.0; do unzip -qo "$v.zip"; done
for bin in go2lean leanfran-go; do
  (cd github.com/*/"$bin"@*; go build -o "$base/.work/$bin" "./cmd/$bin")
done
export LEANFRAN_VERSION=0.17.0 LEANFRAN_GENERATOR_VERSION=15 LEANFRAN_LEAN_VERSION=4.35.0
export LEAN_PATH="$PWD"
cp -r github.com/conao3/*/lean/LeanGoLib .
lean -o LeanGoLib/Go.olean LeanGoLib/Go.lean
python3 ../probe.py
