#!/bin/sh
# Serializes the Fe test contracts (and those of a proofs checkout, if given) with the Fe
# checkout's `ir_corpus` test, then runs `fe-spec-probe` over every contract that serialized.
#
# Usage: scripts/probe-corpus.sh <fe checkout> [<proofs checkout>]
#   CARGO_TARGET_DIR is passed through to cargo. Output goes to .lake/probe/: the JSON files
#   (each contract's, and library.json, the library of all of them),
#   blockers.txt (what stopped the serializer) and probe.txt (each outcome, then a summary).
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
fe=$(cd "$1" && pwd -P)
out=$root/.lake/probe
mkdir -p "$out/json"
files=$( {
  ls -d "$fe"/crates/fe/tests/fixtures/fe_test/*.fe | LC_ALL=C sort
  if [ $# -ge 2 ]; then
    proofs=$(cd "$2" && pwd -P)
    ls -d "$proofs"/FeProofs/*/*.fe | LC_ALL=C sort
    for toml in "$proofs"/FeProofs/*/fe.toml; do dirname "$toml"; done | LC_ALL=C sort
  fi
} | tr '\n' ':' | sed 's/:$//')
(cd "$fe" && IR_CORPUS_OUT="$out/json" LEAN_EXPORT_CORPUS="$files" \
  cargo test --release -p fe-lean-export --test corpus ir_corpus -- --ignored --nocapture \
  2>"$out/cargo.err" >"$out/blockers.txt")
grep "^contracts:" "$out/blockers.txt"
cd "$root"
lake build fe-spec-probe >/dev/null
lake exe fe-spec-probe "$out/json/library.json" $(ls "$out"/json/*.json | grep -v '/library\.json$') \
  >"$out/probe.txt"
grep "^summary" "$out/probe.txt"
