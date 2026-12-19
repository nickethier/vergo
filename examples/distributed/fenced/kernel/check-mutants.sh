#!/bin/sh
# Run with VERGO set to an absolute verifier path or vergo on PATH.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "$(cd "${TMPDIR:-/tmp}" && pwd)/vergo-kernel.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp -R "$src/verify" "$src/kernel.go" "$src/kernel_test.go" "$tmp"
cd "$tmp"
export GOWORK=off
go mod init example.org/kernel
cat >vergo.yaml <<'YAML'
version: 1
platforms: [linux/amd64, linux/386]
targets:
  - {name: next, engine: lean, package: ., func: Next, profile: auto, contract: verify/next/Contract.lean, proof: verify/next/Proof.lean}
  - {name: accept, engine: lean, package: ., func: Accept, profile: auto, contract: verify/accept/Contract.lean, proof: verify/accept/Proof.lean}
YAML

# Require a passing control before changing either independent function.
go test .
"${VERGO:-vergo}" verify

# Wrap from MaxUint64 to zero. Admit an old token after a newer fence.
sed -e 's/return epoch$/return epoch + 1/' -e 's/token >= high/token <= high/' "$src/kernel.go" >kernel.go
if go test . >go.log 2>&1; then
    echo "Mutants passed Go boundary tests" >&2
    exit 1
fi
cat go.log
grep -Fq 'Next(18446744073709551615) = 0' go.log
grep -Fq 'Accept(1, 2) = true' go.log
if "${VERGO:-vergo}" verify >lean.log 2>&1; then
    echo "Mutants passed verification" >&2
    exit 1
fi
cat lean.log
for arch in amd64 386; do
    for target in next accept; do
        grep -Fxq "$target [linux/$arch] verify/$target/Contract.lean proof_error" lean.log
    done
done
