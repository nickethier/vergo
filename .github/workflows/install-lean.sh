#!/bin/sh
# Install elan and the pinned Lean toolchain from lean-toolchain.
set -eu
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSf https://elan.lean-lang.org/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
if [ -n "${GITHUB_PATH:-}" ]; then
  echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
fi
toolchain=$(tr -d '[:space:]' < lean-toolchain)
if ! elan toolchain list | grep -Fq "$toolchain"; then
  elan toolchain install "$toolchain"
fi
elan default "$toolchain"
lean --version
