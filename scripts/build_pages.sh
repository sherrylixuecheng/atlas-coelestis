#!/usr/bin/env bash
# Build a static project site. Original artwork stays in site/.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-build/pages}
if [[ -e "$out" ]]; then
  echo "Choose a fresh output directory: $out" >&2
  exit 1
fi
command -v cwebp >/dev/null || { echo 'Install the WebP command-line tools (cwebp).' >&2; exit 1; }
mkdir -p "$out"
"${PYTHON:-python3.11}" scripts/export_sky.py --out "$out/sky.json"
cp site/*.html site/*.css site/*.js "$out/"
cp -R site/fonts "$out/"
touch "$out/.nojekyll"
for asset in moon nebula galactic-dust notebook-calf notebook-leaf vellum-ivory; do
  cwebp -quiet -q 88 "site/$asset.png" -o "$out/$asset.webp"
  for file in "$out"/*.html "$out"/*.css "$out"/*.js; do
    if grep -qF "$asset.png" "$file"; then
      sed "s/$asset[.]png/$asset.webp/g" "$file" > "$file.tmp"
      mv "$file.tmp" "$file"
    fi
  done
done
du -sh "$out"
