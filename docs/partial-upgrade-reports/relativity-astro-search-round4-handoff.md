# Relativity, astrophysics, and vibration/rotation search round 4

**Date:** 2026-12-19
**Scope:** `catalog/34_SpecialRelativity.toml`, `catalog/47_Astrophysics.toml`, and `catalog/19_VibrationRotation.toml`

## Search result

Only one `proved-partial` entry occurs in the three requested catalogues:

- **AC-16** in Astrophysics, Bondi accretion (`catalog/47_Astrophysics.toml`).
- SpecialRelativity (34) has no `proved-partial` entry.
- VibrationRotation (19) has no `proved-partial` entry.

## Concurrency gate

AC-16's existing statement, proof, and test files have no git diff. The catalogue file `catalog/47_Astrophysics.toml` does have an uncommitted concurrent modification, so the catalogue-side upgrade is not a clean operation. The repository also contains the broader concurrent partial-upgrade batch. The existing `docs/partial-upgrade-reports/AC-16-handoff.md` records the same gate and identifies the next assembly only after the tree is stable.

No Lean, catalogue, proof-queue, sandbox-receipt, or root-import files were changed in this round.

## Closure path when stable

The smallest honest AC-16 assembly remains a conditional child theorem for either the isothermal case or a fixed `1 < γ < 5/3` case. It should assume a positive smooth transonic normalized Mach profile, the already proved normalized Bernoulli relation, and the physical normalization, then conclude the sonic point/value, sonic density relation, and the mass-flux identity. It should leave global physical-field construction, far-field matching, and `γ = 5/3` outside the claim.
