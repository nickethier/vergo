#!/bin/sh
# Fail if Go is not the local 1.26.12 install. A toolchain downloaded into
# GOMODCACHE rejects the standard-library overlays used by native replay,
# and the netip zone gate accepts only this patch's src/net/netip/netip.go.
set -eu
go version
echo "GOTOOLCHAIN=$(go env GOTOOLCHAIN)"
echo "GOROOT=$(go env GOROOT)"
echo "GOMODCACHE=$(go env GOMODCACHE)"
echo "GOOS=$(go env GOOS)"
echo "GOARCH=$(go env GOARCH)"
test "$(go env GOTOOLCHAIN)" = local
goroot=$(go env GOROOT)
modcache=$(go env GOMODCACHE)
case "$goroot" in
  "$modcache"|"$modcache"/*)
    echo "GOROOT is inside GOMODCACHE"
    exit 1
    ;;
esac
case "$(go version)" in
  *" go1.26.12 "*) ;;
  *)
    echo "expected go1.26.12"
    exit 1
    ;;
esac
test -f "$goroot/src/net/netip/netip.go"
gobin=$(readlink -f "$(command -v go)")
want=$(readlink -f "$goroot/bin/go")
test "$gobin" = "$want"
