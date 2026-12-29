#!/bin/sh
# Goes through what a new user does on a Mac: runs the newest released archive,
# then installs Lean with vergo setup and proves a rule. Runs from the root of
# a checkout and works on other platforms too.
set -eu

platform=$(go env GOOS)_$(go env GOARCH)
work=$(mktemp -d)
export VERGO_HOME="$work/home"

echo "== The newest release runs"
releases=https://github.com/nickethier/vergo/releases
# The page of the newest release redirects to its tag.
tag=$(curl -sSf -o /dev/null -w '%{redirect_url}' "$releases/latest")
tag=${tag##*/}
name="vergo_${tag}_$platform"
cd "$work"
curl -sSfL -O "$releases/download/$tag/$name.tar.gz" -O "$releases/download/$tag/checksums.txt"
grep " $name.tar.gz\$" checksums.txt | shasum -a 256 -c -
tar -xzf "$name.tar.gz"
"$name/vergo" version | tee version.txt
grep -qF "vergo $tag " version.txt
"$name/vergo" demo >demo.txt || { cat demo.txt; exit 1; }
grep "passed  RuleCanRefund" demo.txt
cd - >/dev/null

go build -o "$work/bin/vergo" ./cmd/vergo
vergo="$work/bin/vergo"

echo "== Setup installs Lean and builds the proof library"
mkdir "$work/module"
(cd "$work/module" && go mod init example.org/module && "$vergo" setup -yes) | tee "$work/setup.txt"
grep -q "Installed Lean" "$work/setup.txt"
grep -q "Built the proof library" "$work/setup.txt"
test -f "$work/module/.claude/skills/vergo/SKILL.md"

echo "== The demo proves its fix"
"$vergo" demo >"$work/demo.txt" || { cat "$work/demo.txt"; exit 1; }
grep "proved  RuleCanRefund" "$work/demo.txt"

echo "== Verify proves a rule and finds a broken one"
(cd testdata/action/good && "$vergo" verify ./...)
if (cd testdata/action/bad && "$vergo" verify ./...) >"$work/bad.txt" 2>&1; then
  echo "vergo verify did not find the broken rule" >&2
  exit 1
fi
cat "$work/bad.txt"
grep -qF "RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)" "$work/bad.txt"

echo "== The proofs in vergo.yaml pass"
"$vergo" verify
(cd examples/distributed && "$vergo" verify outbox-kernel)
