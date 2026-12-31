#!/usr/bin/env bash
# End-to-end replay script for M08 (Uniform Power-Gap Lower Bounds & Powerful 3-Term Arithmetic Progressions, Lean v4.36.0).
#
# Required environment variables:
#   LEAN_PATH    Must include pinned Mathlib and built lsernau/abc-lean (Theorems.Abc).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/m08-power-gaps-3ap-replay.XXXXXXXX")
printf 'Writing .olean outputs to %s\n' "$out"
mkdir -p "$out/M08"

: "${LEAN_PATH:?Set LEAN_PATH with pinned Mathlib and built lsernau/abc-lean}"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version

check_mod() {
  local mod="$1"
  printf 'Checking M08/%s.lean\n' "$mod"
  (cd "$here" && lean -j"$LEAN_NUM_THREADS" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -R "$here" -o "$out/M08/$mod.olean" "M08/$mod.lean")
}

for unit in Statement PowerGapsAndAPs Audit; do
  check_mod "$unit"
done

printf '\nALL 3 M08 MODULES + AXIOM AUDIT PASSED!\n'
