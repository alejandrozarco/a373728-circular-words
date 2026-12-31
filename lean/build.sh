#!/bin/sh
# Build and check the Lean proof of r(7) = 24 (OEIS A373728) from scratch. About 40 minutes; uses two cores.
#
#   sh lean/build.sh [OUTDIR]        Lean 4.34.1 on PATH   (or: LEAN=/path/to/bin/lean sh lean/build.sh [OUTDIR])
#
# Needs only Lean 4.34.1 (core + Std; no Mathlib, no lake). OUTDIR (default: lean/build) must not exist or must be empty, so no compiled
# file is ever reused. Any error or warning stops the build with a non-zero exit status.
# The search in None23.lean is run by compiled code: the C code that Lean writes for Rosary.lean is compiled with the C compiler shipped
# with Lean and loaded as a library. Without the library the result is the same, but roughly ten times slower.
set -eu
case "${1:-}" in "") OUT="" ;; /*) OUT="$1" ;; *) OUT="$PWD/$1" ;; esac
LEAN="${LEAN:-lean}"
case "$LEAN" in /*) ;; */*) LEAN="$PWD/$LEAN" ;; esac
cd "$(dirname "$0")"
[ -n "$OUT" ] || OUT="$PWD/build"
if [ -e "$OUT" ] && { [ ! -d "$OUT" ] || [ -n "$(ls -A "$OUT")" ]; }; then echo "FAILED: $OUT exists and is not an empty directory"; exit 1; fi
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"; export LEAN_PATH="$OUT"
"$LEAN" --version
"$LEAN" --version | grep -q "version 4\.34\.1," || { echo "FAILED: Lean 4.34.1 is required"; exit 1; }
BIN="$("$LEAN" --print-prefix)/bin"; LEAN="$BIN/lean"
if grep -n -E '\b(sorry|admit|unsafe|implemented_by|extern|csimp|opaque|partial|axiom)\b' Rosary.lean Good24.lean None23.lean Small.lean Seven.lean; then
  echo "FAILED: forbidden keyword"; exit 1; fi
run() { m=$1; shift; echo "== $m"; "$LEAN" -DwarningAsError=true "$@" -o "$OUT/$m.olean" "$m.lean"; }
run Rosary -c "$OUT/Rosary.c"
case "$(uname)" in Darwin) EXT=dylib ;; *) EXT=so ;; esac
"$BIN/leanc" -shared -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o "$OUT/librosary.$EXT" "$OUT/Rosary.c"
echo "== None23 (the long one, in the background)"
"$LEAN" -DwarningAsError=true --load-dynlib="$OUT/librosary.$EXT" -o "$OUT/None23.olean" None23.lean & job=$!
trap 'kill $job 2>/dev/null || true' EXIT
run Small --load-dynlib="$OUT/librosary.$EXT"
run Good24
wait $job || { echo "FAILED: None23"; exit 1; }
trap - EXIT
run Seven
echo "== axioms"
"$LEAN" Axioms.lean > "$OUT/axioms.log"; cat "$OUT/axioms.log"
tr -s ' \n' ' ' < "$OUT/axioms.log" > "$OUT/axioms.txt"
cat > "$OUT/axioms.expected" <<'EOF'
r7 : IsR 7 24 'good24' depends on axioms: [propext, Quot.sound] 'Rosary.gen_complete' depends on axioms: [propext, Classical.choice, Quot.sound] 'r7' depends on axioms: [propext, Classical.choice, Quot.sound, none23._native.native_decide.ax_1_1] 
EOF
[ "$(cat "$OUT/axioms.txt")" = "$(cat "$OUT/axioms.expected")" ] || { echo "FAILED: unexpected axioms"; exit 1; }
echo "== leanchecker"
PATH="$BIN:$PATH" "$BIN/leanchecker" Rosary Good24 None23 Small Seven
echo "BUILD OK"
