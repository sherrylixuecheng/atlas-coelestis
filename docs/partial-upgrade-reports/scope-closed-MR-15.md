# MR-15 scope-closed assembly report

Date checked: 2026-12-20.

This report freezes the finite child scope for MR-15 and records the current
coverage. The parent `MR-15` remains `proved-partial`. No parent claim is
promoted by this report.

## Scope freeze

The admitted finite child is `MR-45`, “Finite-cutoff bounded-window
detailed-balance assembly”. It uses the prescribed radiative diode model with
positive source and cell temperatures, positive supplied generation and dark
flux factors, a finite spectral cutoff, and closed bounded band-gap and voltage
windows. Its conclusion is the conjunction of a joint maximum for the finite
spectral-window efficiency and the unique positive maximum-power voltage for
the supplied diode factors.

The child does not derive Planck-flux prefactors from a device model, optimize
over unbounded gap or voltage domains, establish the numerical one-third
efficiency or an optimal numerical gap, remove nonradiative recombination, or
upgrade the full infinite-spectrum parent theorem.

## Coverage matrix

| Requirement | Existing artifact | Coverage | Gate |
|---|---|---|---|
| Statement | `CoelestisStatements/MaterialsResponse/ShockleyQueisserFiniteCutoffAssembly.lean`, `shockley_queisser_finite_cutoff_assembly` | Complete for the frozen finite scope, with all positivity and bounded-window assumptions explicit | Human statement review remains pending |
| Proof | `Coelestis/MaterialsResponse/ShockleyQueisserFiniteCutoffAssembly.lean`, same declaration | Complete by direct assembly of `radiative_spectral_window_optimum` and `radiative_diode_optimum` | Lean build and comparator need the project toolchain |
| Test | `CoelestisTest/MaterialsResponse/ShockleyQueisserFiniteCutoffAssembly.lean` | Witness for finite-window attainment and known positive-voltage conclusion | Targeted test build pending |
| Catalogue | `catalog/54_MaterialsResponse.toml`, entry `MR-45` | Already registered as `status="proved"`, `module`, `lean`, `by="GPT-6.2 Sol medium"`, and proposition `MR-45.1` | Existing note records exclusions and pending human/sandbox review |
| Parent boundary | `MR-15` in the same catalogue | Correctly remains `proved-partial` | No parent promotion is justified |

## Concurrency and verification record

The worktree contains many concurrent edits, including root imports,
catalogue files, and unrelated Lean modules. The MR-15 finite child files are
tracked and have no local diff in this checkout. An older MR-15 handoff refers
to a restricted assembly draft and a duplicate declaration, but the current
finite child is already present as MR-45 and is the safer closed scope. I did
not overwrite or reconcile concurrent drafts, alter the proof queue, or edit
generated snapshots.

The requested local commands could not run because this environment has no
`lake` executable. The available `python3` is also missing `tomllib`, so
`python3 scripts/comparator.py --run` cannot start. Thus no new comparator or
Lean receipt is claimed here. Re-run the three targeted `lake env lean`
commands and the unsandboxed comparator in the project Lean/Python 3.11
environment before treating the existing MR-45 catalogue record as verified
for this batch.

## Decision

No additional statement/proof/test/config files are added. Adding the
restricted infinite-spectrum assembly would duplicate an unverified draft and
would exceed the frozen finite scope. MR-45 is the existing finite scope-closed
child, while MR-15 remains partial until the full-spectrum band-gap optimum and
the physical flux derivation are addressed or explicitly split into further
children.
