#!/bin/sh
# Installs Quint with vergo setup and works through the starter of
# vergo init-quint: the check finds the bug, the fix passes, and the failing
# steps become a regression test. Runs from the root of a checkout.
set -eu

VERGO_SRC=$(pwd)
work=$(mktemp -d)
export VERGO_SRC VERGO_HOME="$work/home"
go build -o "$work/bin/vergo" ./cmd/vergo
export PATH="$work/bin:$PATH"

vergo setup -quint -lean=false -guide=false -yes
mkdir "$work/deadline"
cd "$work/deadline"
go mod init example.org/deadline
vergo doctor || echo "doctor fails without Lean, which this test does not install"
vergo init-quint
go mod edit -replace=github.com/nickethier/vergo="$VERGO_SRC"
go mod tidy

echo "== The starter has a bug, so this check must fail"
if vergo verify >result.txt 2>&1; then
  cat result.txt
  echo "vergo verify did not find the bug" >&2
  exit 1
fi
cat result.txt
grep -q "pending   model false   code true" result.txt

echo "== The fix must pass"
sed 's/r.Polls > 2/r.Polls >= 2/' quintstarter/request.go >fixed.go
mv fixed.go quintstarter/request.go
vergo regress add -target deadline-go -expect itf .vergo/failures/mbt-*.itf.json
vergo verify
