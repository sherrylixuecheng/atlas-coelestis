#!/usr/bin/env bash
# One command for the repository checks. It regenerates tracked derived files,
# so inspect `git diff` afterwards and do not run it over another agent's edits.
#   scripts/check.sh               catalogue check, regenerate sky.json and the census, check the
#                                  star map's hand-written Lean references (check_site_data.py)
#   scripts/check.sh --lean        also: full Lean build with no sorry/axiom, the statement library,
#                                  and lake comparator on every proved entry (sandboxed: Linux only)
#   scripts/check.sh --lean --no-sandbox   local comparator diagnostics without its sandbox;
#                                         this is not Linux admission evidence
set -euo pipefail
cd "$(dirname "$0")/.."

# Plain commands only: `set -e` does not stop on a failure on the left of `&&`.
python3 scripts/check_catalog.py > /dev/null
echo "catalogue: ok"
python3 scripts/check_proposition_review.py
python3 scripts/sandbox_receipts.py
python3 scripts/export_sky.py
python3 scripts/check_site_data.py
python3 scripts/check_snapshots.py
# Verify the committed proof graph without compiling Lean.
python3 -m unittest discover -s tests -p 'test_interior.py'
python3 scripts/readme_progress.py
if compgen -G "census/raw/*.json" > /dev/null; then python3 scripts/build_census.py; fi

if [[ "${1:-}" == "--lean" ]]; then
  python3 scripts/check_vendor_imports.py --report build/vendor-imports.tsv
  log=$(mktemp)
  set +e
  # CoelestisShared is not a default target; build it explicitly so its sorry check runs.
  { lake build && lake build CoelestisShared; } 2>&1 | tee "$log"
  build_status=${PIPESTATUS[0]}
  set -e
  if (( build_status != 0 )) || grep -qE "^(✖|error)" "$log"; then
    echo "lean: build failed (log: $log)"
    exit "$(( build_status == 0 ? 1 : build_status ))"
  fi
  if grep -qE "declaration uses .sorry." "$log"; then echo "lean: sorry found (log: $log)"; exit 1; fi
  # grep exits 0 on a match, 1 on none, 2 on an error (e.g. a missing directory).
  axiom_status=0
  grep -rnE "^\s*(@\[[^]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\s" \
    Coelestis CoelestisShared CoelestisStatements CoelestisTest || axiom_status=$?
  if (( axiom_status == 0 )); then echo "lean: axiom declared"; exit 1; fi
  if (( axiom_status != 1 )); then echo "lean: axiom check failed (grep status $axiom_status)"; exit 1; fi
  echo "lean: ok"
  # Statements are proved by `sorry` on purpose; they only have to elaborate.
  log=$(mktemp)
  set +e
  lake build CoelestisStatements +CoelestisStatements.IsolatedImports +CoelestisTest.StatementImports 2>&1 | tee "$log"
  build_status=${PIPESTATUS[0]}
  set -e
  if (( build_status != 0 )) || grep -qE "^(✖|error)" "$log"; then
    echo "statements: build failed (log: $log)"
    exit "$(( build_status == 0 ? 1 : build_status ))"
  fi
  echo "statements: ok"
  python3 scripts/comparator.py --run ${2:+"$2"}
fi
