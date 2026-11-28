#!/bin/sh
# Regenerates fixtures/ from a Fe checkout through the compiler's command line, as a user's build
# produces them: builds the checkout's `fe`, then for each fixture source of its
# crates/lean-export/tests/fixtures runs `fe build --emit spec-ir --contract <C>` with
# `--spec-ir-library fixtures/library.json`, so that every fixture's contract file is linked
# against one library, and copies the contract file to fixtures/<name>.json and its source to
# fixtures/<name>.fe.  Each file records its provenance (compiler commit, source hashes,
# settings, bytecode hashes); the checkout must be clean, so that the commit it records is the
# code that ran.
#
# Usage: scripts/sync-fixtures.sh <fe checkout>
#   CARGO_TARGET_DIR is passed through to cargo.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
fe=$(cd "$1" && pwd -P)
if [ -n "$(git -C "$fe" status --porcelain)" ]; then
  echo "sync-fixtures: $fe has uncommitted changes" >&2
  exit 1
fi
(cd "$fe" && cargo build --release -p fe)
bin=${CARGO_TARGET_DIR:-$fe/target}/release/fe
# The commit `fe` records is the one it was built with, which a target directory shared with
# another checkout can leave stale.
head=$(git -C "$fe" rev-parse HEAD)
built=$("$bin" --version | sed -n 's/.*(\(.*\)).*/\1/p')
case "$head" in
  "${built:-none}"*) ;;
  *)
    echo "sync-fixtures: $bin reports the commit '$built', $fe is at $head" >&2
    exit 1
    ;;
esac
work=$(mktemp -d)
library=$root/fixtures/library.json
rm -f "$library"
# <source under tests/fixtures> <contract>
while read -r src contract; do
  name=$(basename "$src")
  mkdir -p "$work/$name"
  cp "$fe/crates/lean-export/tests/fixtures/$src.fe" "$work/$name/$name.fe"
  "$bin" build --emit spec-ir --contract "$contract" --spec-ir-library "$library" \
    --out-dir "$work/$name/out" "$work/$name/$name.fe" >/dev/null
  cp "$work/$name/out/$contract.spec-ir.json" "$root/fixtures/$name.json"
  cp "$work/$name/$name.fe" "$root/fixtures/$name.fe"
done <<EOF
scalar_store FeScalarStore
erc20 FeERC20
ints Ints
enums Enums
loops Loops
lane_holds Lanes
trust Trust
immutables Immutables
ir/review Review
ir/review2 Review2
ir/review3 Review3
ir/review4 Review4
ir/init_pattern InitPattern
const_default ConstDefaults
EOF
