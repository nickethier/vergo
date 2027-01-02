#!/bin/sh
# Works through the deadline example: the
# check finds the bug, the fix passes, and the failing steps become a
# regression test. Runs from the root of a checkout.
set -eu

VERGO_SRC=$(pwd)
work=$(mktemp -d)
export VERGO_SRC VERGO_HOME="$work/home"
go build -o "$work/bin/vergo" ./cmd/vergo
export PATH="$work/bin:$PATH"

cp -R examples/models/deadline "$work/deadline"
cd "$work/deadline"
go mod edit -replace=github.com/nickethier/vergo/pkg="$VERGO_SRC/pkg"
go mod tidy
vergo doctor

echo "== Every run of the model up to 4 steps"
vergo model verify -spec deadline/deadline.qnt -module deadline -invariant timely -max-steps 4

echo "== The Quint that Apalache needs runs here"
vergo setup -quint -lean=false -guide=false -yes
"$VERGO_HOME"/quint-*/bin/quint --version

echo "== The example has a bug, so this check must fail"
if vergo verify >result.txt 2>&1; then
  cat result.txt
  echo "vergo verify did not find the bug" >&2
  exit 1
fi
cat result.txt
grep -q "pending   model false   code true" result.txt

echo "== The fix must pass"
sed 's/r.Polls > 2/r.Polls >= 2/' deadline/request.go >fixed.go
mv fixed.go deadline/request.go
vergo regress add -target deadline-go -expect itf .vergo/failures/mbt-*.itf.json
vergo verify
