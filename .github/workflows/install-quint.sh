#!/bin/sh
# Installs Quint, which runs Apalache for the checks with bmc_backend: apalache.
# Quint 0.35.0 discovers the evaluator via GitHub's rate-limited release API.
# Populate its cache from the matching Linux x64 release before running tests.
set -eu

npm install --prefix "$RUNNER_TEMP/quint" @informalsystems/quint@0.35.0

version=v0.8.0
asset=quint_evaluator-x86_64-unknown-linux-gnu.tar.gz
sha256=774020b648a887f511d040fd564a8223c62a996b80f8dc50ea24d8630235be51
dest="${QUINT_HOME:-$HOME/.quint}/rust-evaluator-$version"
archive="$RUNNER_TEMP/$asset"

curl -fsSL --retry 4 --connect-timeout 15 --max-time 120 \
  "https://github.com/quint-co/quint/releases/download/evaluator/$version/$asset" \
  -o "$archive"
printf '%s  %s\n' "$sha256" "$archive" | sha256sum -c -
mkdir -p "$dest"
tar -xzf "$archive" -C "$dest" quint_evaluator
chmod +x "$dest/quint_evaluator"
