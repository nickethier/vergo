#!/bin/sh
# Build the release archives and checksums into an empty directory outside the
# checkout. A directory inside it would mark the build as modified.
# Usage: sh scripts/build-release.sh OUTPUT_DIR [TAG]
# With TAG, fail unless the binaries carry exactly that version.
set -eu
out="${1:?usage: build-release.sh OUTPUT_DIR [TAG]}"
tag="${2:-}"
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$(dirname "$0")/.."
case "$out/" in "$(pwd)"/*) echo "output directory must be outside the checkout" >&2; exit 1 ;; esac
test -z "$(ls -A "$out")" || { echo "$out is not empty" >&2; exit 1; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# go.work takes the library from this checkout. Its tag may not be on the module
# proxy yet.
export CGO_ENABLED=0 GOWORK="$PWD/go.work" GOFLAGS=

# The Go command stamps the version from the tag on HEAD.
go build -trimpath -o "$work/vergo" ./cmd/vergo
"$work/vergo" version
version=$("$work/vergo" version | cut -d' ' -f2)
if [ -n "$tag" ] && [ "$version" != "$tag" ]; then
  echo "expected version $tag, got $version" >&2
  exit 1
fi

# Binary distributions must carry the notices of the Go library and modules.
notices="$work/THIRD_PARTY_LICENSES"
{
  echo "=== Go standard library"
  cat "$(go env GOROOT)/LICENSE"
} > "$notices"
go list -deps -f '{{with .Module}}{{if not .Main}}{{.Path}} {{.Version}} {{.Dir}}{{end}}{{end}}' ./cmd/vergo \
  | sort -u > "$work/modules"
while read -r path module_version dir; do
  printf '\n=== %s %s\n' "$path" "$module_version"
  cat "$dir/LICENSE"
  if [ -f "$dir/NOTICE" ]; then cat "$dir/NOTICE"; fi
done < "$work/modules" >> "$notices"

for platform in linux/amd64 linux/arm64 darwin/amd64 darwin/arm64; do
  goos=${platform%/*} goarch=${platform#*/}
  name="vergo_${version}_${goos}_${goarch}"
  mkdir "$work/$name"
  GOOS=$goos GOARCH=$goarch go build -trimpath -ldflags="-s -w" -o "$work/$name/vergo" ./cmd/vergo
  cp LICENSE README.md "$notices" "$work/$name/"
  tar -C "$work" -czf "$out/$name.tar.gz" "$name"
done
cd "$out"
sha256sum ./*.tar.gz | sed 's|\./||' > checksums.txt
cat checksums.txt
