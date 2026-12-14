## Summary · 改动说明

<!-- Briefly describe what this PR changes, which catalogue IDs or files are affected, and why. -->

- Related catalogue / proposition ID(s):
- Related issue (if any):

## Type of change · 改动类型

- [ ] Scientific review, missing hypothesis, citation (`catalog/`, `catalog/refs/`, `catalog/explain/`)
- [ ] Lean statement, test, or proof (`CoelestisStatements/`, `CoelestisTest/`, `Coelestis/`)
- [ ] Third-party Lean port (`vendor/` + `PORTING.md` + `docs/imports.md`)
- [ ] Front end, design, or documentation (`site/`, `docs/`, `README*`)

## Verification · 核查记录

Please report honestly what ran and what remains pending (see `CONTRIBUTING.md` and `AGENTS.md`):

- [ ] `python3 scripts/check_catalog.py`
- [ ] `python3 scripts/check_proposition_history.py --base HEAD` (if `propositions` changed)
- [ ] `bash scripts/check.sh`
- [ ] Lean build (`lake build`, `lake build CoelestisStatements`, zero `sorry` in `Coelestis/` and `CoelestisTest/`, no new `axiom`)
- [ ] `python3 scripts/comparator.py --run <ID>` (note whether Linux sandboxed or macOS `--no-sandbox`)
- [ ] Site check (`python3 scripts/export_sky.py`, `python3 scripts/check_site_data.py`, local browser console clean)

## Provenance & AI disclosure · 来源与署名

- [ ] Citations in `ref` are verified against DOI / arXiv / ISBN (never from memory).
- [ ] Third-party code retains its licence and attribution; porting edits are recorded in `PORTING.md`.
- [ ] If AI assisted with statements or proofs, `by` / working notes record it accurately without guessing models.
- [ ] Generated files were produced by scripts, not hand-edited.
