#!/bin/zsh
# The three catalogue/review checkers, with exit codes. Run after every registration.
cd "${ATLAS_ROOT:-$PWD}" || exit 2
[[ -f Coelestis.lean && -f lean-toolchain ]] || {
  echo "Run from the Atlas Coelestis root or set ATLAS_ROOT." >&2
  exit 2
}
P=$(command -v python3.11 || echo $HOME/.local/bin/python3.11)
# Optional IDs label review findings. Every check still runs against the whole checkout.
log=$(mktemp) || exit 2
trap 'rm -f "$log"' EXIT
"$P" scripts/check_catalog.py > "$log" 2>&1
c=$?
if (( c )); then cat "$log"; fi
echo "check_catalog rc=$c"
focus=()
if (( $# )); then focus=(--focus "$@"); fi
"$P" scripts/check_proposition_review.py "${focus[@]}"
r=$?
echo "check_proposition_review rc=$r"
"$P" scripts/check_proposition_history.py --base HEAD
h=$?
echo "check_proposition_history rc=$h"
exit $(( c || r || h ))
