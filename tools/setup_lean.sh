#!/usr/bin/env bash
# Install elan + the Lean toolchain pinned in lean/lean-toolchain, then fetch
# the prebuilt Mathlib cache. Idempotent. If release.lean-lang.org is not
# reachable, the toolchain is fetched from GitHub releases instead.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | bash -s -- -y --default-toolchain none
fi

TC="$(cat "$ROOT/lean/lean-toolchain")"          # e.g. leanprover/lean4:v4.37.0-rc2
if ! elan toolchain list | grep -q "^${TC}"; then
  if ! elan toolchain install "$TC"; then
    V="${TC##*:v}"
    DEST="$HOME/lean-toolchains"; mkdir -p "$DEST"; TMP="$(mktemp -d)"
    curl -sSfL -o "$TMP/lean.tar.zst" \
      "https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.tar.zst"
    python3 -c "import zstandard" 2>/dev/null || pip install -q zstandard
    python3 - "$TMP/lean.tar.zst" "$DEST" <<'PY'
import sys, tarfile, zstandard
with open(sys.argv[1], 'rb') as f, zstandard.ZstdDecompressor().stream_reader(f) as r:
    tarfile.open(fileobj=r, mode='r|').extractall(sys.argv[2])
PY
    rm -rf "$TMP"
    elan toolchain link "$TC" "$DEST/lean-$V-linux"
  fi
fi

cd "$ROOT/lean"
lake exe cache get
lake build
