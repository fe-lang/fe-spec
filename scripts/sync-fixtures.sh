#!/bin/sh
# Regenerates fixtures/*.json from a Fe checkout: blesses the IR golden tests of
# crates/lean-export there and copies each golden JSON file here, with the Fe source it was
# serialized from (fixtures/<name>.fe), and records the checkout's commit in fixtures/fe.rev.
#
# Usage: scripts/sync-fixtures.sh <fe checkout>
#   CARGO_TARGET_DIR is passed through to cargo.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
fe=$(cd "$1" && pwd -P)
(cd "$fe" && LEAN_EXPORT_BLESS=1 cargo nextest r --release -p fe-lean-export --test ir)
for json in "$fe"/crates/lean-export/tests/golden/ir/*.json; do
  cp "$json" "$root/fixtures/"
  src="$fe/crates/lean-export/tests/fixtures/$(basename "$json" .json).fe"
  if [ -f "$src" ]; then cp "$src" "$root/fixtures/"; fi
done
git -C "$fe" rev-parse HEAD > "$root/fixtures/fe.rev"
