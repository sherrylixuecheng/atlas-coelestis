#!/usr/bin/env bash
# Build a static project site. Original artwork stays in site/.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-build/pages}
if [[ -e "$out" ]]; then
  echo "Choose a fresh output directory: $out" >&2
  exit 1
fi
# Local previews may use a dirty worktree. Release builds opt in to this gate
# so concurrent edits cannot be presented as the committed snapshot.
if [[ "${ATLAS_RELEASE_SNAPSHOT:-0}" == 1 ]]; then
  if ! git diff --quiet HEAD -- || [[ -n "$(git ls-files --others --exclude-standard)" ]]; then
    echo "Release snapshot requires a clean worktree at HEAD; refusing dirty source tree." >&2
    exit 1
  fi
fi
# Check the existing snapshot before creating output or exporting other data.
# This validates catalogue and selected roots only; it does not rebuild Lean
# or prove that the snapshot captures the latest proof dependencies.
if ! "${PYTHON:-python3.11}" -m unittest discover -s tests -p test_interior.py; then
  echo "Proof snapshot validation failed; update it after building Lean, then retry." >&2
  exit 1
fi
parent=$(dirname "$out")
mkdir -p "$parent"
stage=$(mktemp -d "$parent/.pages.XXXXXX")
cleanup() {
  [[ -L "$out" ]] && rm -f "$out"
  rm -rf "$stage"
}
trap cleanup EXIT HUP INT TERM
ln -s "$stage" "$out"
"${PYTHON:-python3.11}" scripts/export_sky.py --out "$out/sky.json"
cp site/*.html site/interior.gz site/editions.json site/anatomia.json "$stage/"
cp -R site/js site/css site/fonts "$stage/"
touch "$stage/.nojekyll"
cp -R site/assets "$stage/"
rm "$out"
mv "$stage" "$out"
trap - EXIT HUP INT TERM
du -sh "$out"
