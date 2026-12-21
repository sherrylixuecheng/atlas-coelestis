# EA-14 scope-closed audit

Date: 2026-12-20

## Scope freeze

EA-14 remains the general Eshelby inclusion claim that a uniform eigenstrain
inside an ellipsoid produces a uniform interior strain. The audit freezes the
following finite candidate scope as a possible child. It uses an axis-aligned
ellipsoid, an affine displacement with an arbitrary `3 × 3` matrix, isotropic
Hooke stress, and an explicitly constant exterior stress equal to the interior
stress. The candidate asserts affine-strain uniformity, interior bulk balance,
exterior bulk balance, and pointwise traction equality. It does not assert a
decaying exterior displacement, an infinite-domain boundary-value solution,
uniqueness, or the general Eshelby theorem.

The constant exterior stress is an explicit finite model. It is therefore a
useful scope-closed algebraic assembly, but it should not be described as the
physical infinite-domain inclusion result.

## Coverage matrix

| Required component | Existing artifact | Coverage | Gate |
|---|---|---|---|
| Affine displacement gradient and uniform strain | `Coelestis/Elasticity/EshelbyEllipsoidAffineAnsatz.lean` | proved locally | targeted Lean build |
| Interior affine Hooke-stress equilibrium | `Coelestis/Elasticity/EshelbyEllipsoidBulkEquilibrium.lean` | proved locally | targeted Lean build |
| Ellipsoid traction functional | `Coelestis/Elasticity/EshelbyEllipsoidTractionMatching.lean` | proved locally | targeted Lean build |
| Explicit constant exterior stress and matching | `Coelestis/Elasticity/EshelbyEllipsoidExplicitUniformExterior.lean` | proved locally | targeted Lean build |
| Finite assembly statement | `CoelestisStatements/Elasticity/EshelbyEllipsoidFiniteModelAssembly.lean` | statement with `sorry` | statement build and human review |
| Finite assembly proof | `Coelestis/Elasticity/EshelbyEllipsoidFiniteModelAssembly.lean` | proof present | Lean build and comparator |
| Regression tests | `CoelestisTest/Elasticity/EshelbyEllipsoidFiniteModelAssembly.lean` | witness and identity check present | targeted test build |
| Parent wrapper | `Coelestis/Elasticity/EshelbyEllipsoidParentFiniteModel.lean` | proof present, not registered as a child | catalogue decision after verification |

## Duplicate and ownership check

The catalogue has no registered EA-14 child for this finite ellipsoid model.
It currently lists only EA-36, EA-43 and EA-44 as crosslisted partial results.
The proof queue still records the spherical shear chain and the general
ellipsoid as open. Existing finite-model files are already part of a concurrent
Elasticity work chain in the shared working tree, with modified root imports
and catalogue files. This audit therefore does not alter those files or claim
ownership of their pending changes.

## Decision

The finite model is a plausible reusable assembly for a new scope-closed child,
but it cannot be promoted in this pass. `lake` is unavailable in the current
environment, so the required targeted Lean build and local unsandboxed
comparator cannot be run. The concurrent modifications also prevent a safe
catalogue or proof-queue update without risking another agent's work. Keep
EA-14 at `proved-partial` and retain this report as the scope freeze. A later
owner pass can run the three targeted builds, the comparator, the catalogue
checker, and then register the child with author `GPT-6.2 Sol medium` only after
those gates pass and the statement receives human review.
