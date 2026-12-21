# AC-16 scope freeze and coverage matrix

**Checked:** 2026-12-20
**Parent:** AC-16, Bondi accretion
**Decision:** retain AC-16 as `proved-partial`; use the already registered AC-41 as the finite scope-closed child. No duplicate AC-16 child is added in this pass.

## Concurrency and scope freeze

The worktree contains concurrent edits in `catalog/47_Astrophysics.toml`, `Coelestis/Astrophysics/BondiLocalSonicRelations.lean`, and the shared root/import and catalogue files. The AC-16 assembly files themselves are present from the existing baseline and are not modified here. This report does not overwrite those edits or regenerate shared snapshots.

The frozen child scope is the fixed polytropic range `1 < γ < 5/3`, with a supplied normalized Mach profile, explicit continuity and Bernoulli certificates, positive physical quantities, and a differentiable positive sonic crossing. The child concludes only the normalized sonic Mach value, local sonic radius and density identities, and the mass-flux formula. It does not assert construction or uniqueness of global physical fields, far-field matching, the endpoint `γ = 5/3`, Bondi–Hoyle–Lyttleton flow, radiation feedback, or relativistic accretion.

## Coverage matrix

| Component | Existing artifact | Coverage | Gate / limitation |
|---|---|---|---|
| Isothermal local relations | `Coelestis/Astrophysics/BondiAccretion.lean` and AC-25 | Proved scoped declarations | Assumes a differentiable sonic crossing and physical certificates |
| Polytropic local relations | `Coelestis/Astrophysics/BondiPolytropic.lean` and AC-27 | Proved scoped declarations | Fixed `1 < γ < 5/3`; no global field construction |
| Normalized branch | `BondiPolytropicGlobalBranch.lean`, `BondiTransonicProfiles.lean`, AC-31/AC-32 | Proved dimensionless profile results | Profile-level branch selection only |
| Local sonic assembly | `BondiLocalSonicRelations.lean`, AC-39 | Proved local identities | Physical solution and sonic crossing remain hypotheses |
| Conditional child assembly | `BondiPolytropicConditionalAssembly.lean`, AC-41 | Statement, proof, test and catalogue entry already present | Existing registration uses `by = GPT-6.2 Sol medium`; human review and Linux sandbox comparator remain pending |
| Parent AC-16 | `catalog/47_Astrophysics.toml` | `proved-partial` | Global existence, uniqueness, regularity and far-field matching are explicitly excluded |

## Verification status

No new Lean or catalogue files were written by this audit. AC-41 is an existing committed assembly rather than a new promotion, so this pass does not alter its catalogue status or proof queue. A fresh targeted build/comparator should be run only after the concurrent BondiLocal and catalogue edits settle. The current report therefore records the safe freeze and the exact remaining verification gate without claiming a new verification result.

In this environment, `lake` is unavailable (`command not found`) and the catalogue checker cannot start because the system Python lacks `tomllib`. These are environment blockers, not evidence for changing AC-41 or AC-16 status.
