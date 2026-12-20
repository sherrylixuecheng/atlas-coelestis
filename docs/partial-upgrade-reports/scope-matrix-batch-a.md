# Batch A scope freeze and coverage matrix

Date: 2026-12-20

This report freezes the smallest honest finite or local versions for FL-06,
PS-15 and PL-11. It is an audit of the current statement, proof and test
artifacts. It does not change catalogue status, proposition IDs, proof queues
or Lean files.

## Scope decisions

| Parent | Frozen version | Parent decision | Scope outside the version |
|---|---|---|---|
| FL-06 | Prescribed explicit Cartesian Stokes field exterior to a sphere | Keep FL-06 `proved-partial`; use the registered FL-50/FL-59 assembly as the finite child | Exterior uniqueness, derivation of the field, and a proved uniform far-field limit |
| PS-15 | Finite-dimensional director-gradient invariant classification and Frank energy on a Cartesian box | Keep PS-15 `proved-partial`; treat the box result as a bounded-domain child | General domains, defects, and chiral `q₀` terms |
| PL-11 | Conditional local axisymmetric balance on an open positive-radius domain with transverse flux and connected levels | Keep PL-11 `proved-partial`; retain PL-29 and PL-41 as scoped supporting results | Global nested flux surfaces, disconnected levels, critical points, and magnetic-axis regularity |

## FL-06 — explicit Stokes sphere field

The frozen object is a positive-radius sphere with the classical Cartesian
velocity and pressure supplied by the existing definitions. The theorem checks
incompressibility, stationary Stokes momentum balance, zero velocity on the
sphere, and integrated traction `6 * π * μ * a * U * e`. The field is an input,
so this version does not establish existence or uniqueness of an exterior flow.

| Component | Proposition or artifact | Lean file | Coverage | Gap or gate |
|---|---|---|---|---|
| Definitions and differential identities | `FL-61.1`, `FL-61.2`, `FL-56.1`, `FL-56.2` | `Coelestis/ContinuumMechanics/StokesCartesianDivergence.lean`, `StokesSphereMomentum.lean` | Present as registered children | Each declaration still needs the normal review and comparator gates |
| Surface traction and drag | `FL-50.1`, `FL-50.2` / `FL-59.1` | `Coelestis/ContinuumMechanics/StokesSphereAssembly.lean` | Assembly proof present | Catalogue child and parent scope must remain synchronized |
| Statement contract | `stokes_sphere_cartesian_solution_drag_assembly` | `CoelestisStatements/ContinuumMechanics/StokesSphereAssembly.lean` | Present with `sorry` statement | Human scientific review pending |
| Non-vacuity and known answer | Assembly witness using `stokesSphereForce` | `CoelestisTest/ContinuumMechanics/StokesSphereAssembly.lean` | Present | Test does not independently check the full assembled conjunction |
| Far-field condition | Planned in the parent wording | Existing assembly module | Not in the registered theorem conclusion | Add and test a precise limit or bound before claiming it |

**Upgrade threshold:** a scope-closed child needs the statement/proof/test
interfaces aligned, a precise far-field result if that condition is retained,
human review, permitted-axiom checks, and an accepted sandbox comparator. The
uniqueness theorem remains a separate version.

## PS-15 — Frank elastic energy

The frozen version uses a finite-dimensional director gradient for a nonpolar,
nonchiral nematic with `n` identified with `-n`. It includes the invariant
classification and integration of the saddle-splay divergence over a Cartesian
box `Icc a b`. The box hypotheses include differentiability and integrability
of the director, gradient and mixed derivatives.

| Component | Proposition or artifact | Lean file | Coverage | Gap or gate |
|---|---|---|---|---|
| Director frame and tangency | `frank_director_frame_exists`, `frank_unit_director_tangent`, `frankDirectorFrame_spec` | `Coelestis/SoftMatter/FrankEnergyAssembly.lean` | Proofs present | Declaration-by-declaration review remains required |
| Pointwise invariant classification | `frank_orthogonal_classification` | `Coelestis/SoftMatter/FrankEnergyAssembly.lean` and `FrankInvariantReduction.lean` | Present | Scope is director-aligned finite-dimensional algebra |
| Box energy assembly | `frank_energy_box` | `Coelestis/SoftMatter/FrankEnergyAssembly.lean` | Proof present and calls the box flux lemma | Current handoff records a statement/proof/test interface mismatch in related saddle-splay work. Reconcile before promotion |
| Box flux/divergence support | `PS-110.1`, `PS-110.2`, related saddle-splay files | `Coelestis/SoftMatter/FrankSaddleSplay*.lean`, `FrankFrameBoundary.lean` | Supporting results present | Verify exact hypotheses and registered proposition ownership |
| Witnesses and known answers | splay-only invariant, bend value, uniform director | `CoelestisTest/SoftMatter/FrankEnergyAssembly.lean` | Present | Tests do not cover the full arbitrary-field integral identity |

**Upgrade threshold:** resolve the statement/proof/test mismatch, verify every
box-flux hypothesis and source anchor, then pass targeted build, axiom,
comparator and human-review gates. General-domain boundary formulas, defects
and chiral terms must remain explicit exclusions.

## PL-11 — conditional Grad–Shafranov assembly

The frozen version is local and conditional. On an open `D ⊂ ℝ × ℝ`, assume
positive cylindrical radius, positive permeability, a `C¹` poloidal flux with
nonzero `Z` derivative, differentiable `F` and `p`, connected level sets, and
the cylindrical field/current force-balance identities as hypotheses. The
conclusion is that `F` and `p` factor through `ψ`. The pointwise scalar
Grad–Shafranov reduction is the separate PL-29.1 result.

| Component | Proposition or artifact | Lean file | Coverage | Gap or gate |
|---|---|---|---|---|
| Regular-curve constancy | `PL-76.1` | `Coelestis/Plasma/GradShafranovFluxFunctions.lean` | Proof present | Review and comparator gates remain |
| Local chart and connected-level factorization | `PL-41.1`–`PL-41.4` | `GradShafranovFluxChart.lean`, `GradShafranovConnectedFlux.lean` | Registered supporting proofs | Check each declaration and its direct test |
| Pointwise scalar equation | `PL-29.1` | `Coelestis/Plasma/GradShafranovLocal.lean` | Separate local result | Does not derive global flux surfaces |
| Parent-facing assembly | `gradShafranov_conditional_flux_assembly` | `CoelestisStatements/Plasma/GradShafranovFluxAssembly.lean`, `Coelestis/Plasma/GradShafranovFluxAssembly.lean` | Statement and proof present | Must be checked against the current catalogue and comparator receipt |
| Non-vacuity and known answer | constant-field witnesses and rectangle factorization example | `CoelestisTest/Plasma/GradShafranovFluxAssembly.lean` | Present | Witnesses do not establish the general assembly independently |

**Upgrade threshold:** close the assembly's statement/proof/test and catalogue
interfaces, verify all direct hypotheses, and pass targeted build, permitted
axiom, comparator and human-review gates. Closed nested surfaces, critical
points and the magnetic axis require separate results.

## Common gates

For all three versions, “scope closed” requires aligned statement, proof and
test files for every registered proposition, checked source anchors, a targeted
Lake build, permitted-axiom output, an accepted comparator result, and human
scientific review. Current local artifacts do not by themselves certify the
Linux sandbox comparator or human review.
