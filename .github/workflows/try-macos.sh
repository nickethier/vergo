#!/bin/sh
# Goes through what a new user does on a Mac: runs the newest released archive,
# then installs Lean with vergo setup and proves a rule. Runs from the root of
# a checkout and works on other platforms too.
set -eu

platform=$(go env GOOS)_$(go env GOARCH)
root=$(pwd)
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
# Check the released binary on the refund example. try needs only Go.
(cd "$root/examples/rules/refund" && "$work/$name/vergo" try) | tee "$work/release-try.txt"
grep -q "passed   RuleCanRefund" "$work/release-try.txt"
cd "$root"

go build -o "$work/bin/vergo" ./cmd/vergo
vergo="$work/bin/vergo"

echo "== Setup installs Lean and builds the proof library"
mkdir "$work/module"
(cd "$work/module" && go mod init example.org/module && "$vergo" setup -yes) | tee "$work/setup.txt"
grep -q "Installed Lean" "$work/setup.txt"
grep -q "Built the proof library" "$work/setup.txt"
test -f "$work/module/.claude/skills/vergo/SKILL.md"

echo "== The refund example finds the bug and proves the fix"
refund="$work/refund"
cp -R examples/rules/refund "$refund"
# Put the wrapping return back so try can show the counterexample.
python3 - "$refund/pay.go" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
text = path.read_text()
old = "refunded <= paid && amount <= paid-refunded"
new = "refunded+amount <= paid"
if old not in text:
    raise SystemExit("refund example is missing the fixed return")
path.write_text(text.replace(old, new, 1))
PY
if (cd "$refund" && "$vergo" try) >"$work/refund-try.txt" 2>&1; then
  cat "$work/refund-try.txt"
  echo "vergo try did not find the wrapping bug" >&2
  exit 1
fi
cat "$work/refund-try.txt"
grep -qF "RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)" "$work/refund-try.txt"
(cd examples/rules/refund && "$vergo" verify ./...) >"$work/refund.txt" || { cat "$work/refund.txt"; exit 1; }
cat "$work/refund.txt"
grep -q "proved   RuleCanRefund" "$work/refund.txt"

echo "== Verify proves a rule and finds a broken one"
(cd testdata/action/good && "$vergo" verify ./...)
if (cd testdata/action/bad && "$vergo" verify ./...) >"$work/bad.txt" 2>&1; then
  echo "vergo verify did not find the broken rule" >&2
  exit 1
fi
cat "$work/bad.txt"
grep -qF "RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)" "$work/bad.txt"

echo "== The proofs in vergo.yaml pass"
"$vergo" verify evaluator-bool matrix outbox-kernel
