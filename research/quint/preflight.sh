#!/bin/sh
set -eu
cd "$(dirname "$0")"

export PATH="/usr/local/go/bin:$HOME/.elan/bin:$PWD/node_modules/.bin:$PATH"
if [ -d /usr/lib/jvm/zulu-21-amd64 ]; then
  export JAVA_HOME=/usr/lib/jvm/zulu-21-amd64
  export PATH="$JAVA_HOME/bin:$PATH"
fi

echo "== Toolchains =="
go version
go env GOOS GOARCH GOVERSION
lean --version
quint --version
java -version 2>&1 | head -n 2

echo "== Fixture baseline tests =="
(cd fixtures && go test -race -count=1 ./...)

echo "== Quint smoke (Rust simulator + ITF + Apalache verify) =="
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/smoke.qnt" <<'QNT'
module smoke {
  var x: int
  action init = x' = 0
  action inc = all { x < 3, x' = x + 1 }
  action dec = all { x > 0, x' = x - 1 }
  action step = any { inc, dec }
  val inv = x >= 0 and x <= 3
  val reachedTop = x == 3
}
QNT
quint typecheck "$tmp/smoke.qnt"
quint run --backend=rust --max-samples=100 --max-steps=12 --invariant=inv --witnesses=reachedTop --mbt --out-itf="$tmp/smoke.itf.json" "$tmp/smoke.qnt"
(cd "$tmp" && quint verify --max-steps=5 --invariant=inv "$tmp/smoke.qnt")
echo "Preflight OK"
