# Batch C scope freeze and coverage matrix

This matrix freezes the smallest finite or explicitly conditional versions that
can be considered for the three `proved-partial` parents. It is an audit of the
current catalogue and Lean tree. It does not promote a parent entry or imply
human review or sandboxed comparator acceptance.

## Scope freeze

### CD-11 Nagaoka

The frozen version is the finite CAR one-hole Tasaki-form theorem. There are
finitely many sites and spin orbitals in an explicit site-major order. The
Hamiltonian is the projected hopping operator on occupations with exactly one
hole, with symmetric nonnegative hopping, zero diagonal, a nonempty
fixed-down-spin sector, and explicit connectivity hypotheses for both the site
graph and the one-hole configuration graph. The conclusion is a real
hole-gauge energy lower bound, equality for real multiples of the Perron lift,
and maximal spin for the formal `totalSpinSq` on each enumerated spin fibre.
The complete-positive graph child discharges configuration connectivity when
all distinct-site hoppings are positive.

This is a conditional finite-dimensional result. It does not cover general
lattice connectivity, the identification of `totalSpinSq` with the full CAR
total-spin operator, complex-phase uniqueness, states outside the fixed
one-hole sector, many holes, or thermodynamic limits. The original CD-11
parent therefore remains partial unless a separately named conditional scope
is promoted.

### PS-11 reptation

The frozen version is the prescribed fixed-tube renewal model. `N > 0`, the
tube has the supplied finite exit-mean equation with Rouse-scaled holding
time, and renewal increments have the supplied integrability and centered
diagonal covariance data. The conclusion is the exact cubic exit-time factor
and inverse-square renewal diffusivity factor.

This is an assumption-based finite model. It does not derive renewal or
diffusion from microscopic polymer dynamics, and excludes contour-length
fluctuations, constraint release, continuum matching, and the observed
approximately `N^3.4` law. Those omissions keep the PS-11 parent partial.

### PS-21 Percus--Yevick

The frozen version is the finite algebraic hard-sphere closure below close
packing. For `eta < 1` and positive core radius, the supplied Baxter coefficient
equations and direct-correlation integral equation are assumptions. They imply
the stated cubic core polynomial, together with the derivative of the supplied
compressibility-route reduced pressure.

This version treats the core closure and Ornstein--Zernike reduction as inputs.
It does not establish physical validity of the closure, derive the
Ornstein--Zernike reduction from a fluid model, prove the virial route, or cover
other potentials. The PS-21 parent remains partial for those reasons.

## Coverage matrix

| parent and component | proposition / declaration | statement | proof | test | status and remaining gap |
|---|---|---|---|---|---|
| CD-11 definitions and CAR encoding | `CD-56.5`--`CD-56.8`, `mem_oneHoleOccupation`, `oneHoleOccupation_occupation`, `oneHoleOccupation_injective`, `oneHoleOccupation_hop` | `CoelestisStatements/CondensedMatter/NagaokaOneHole.lean`, `OneHoleCARProjection.lean` | `Coelestis/CondensedMatter/NagaokaOneHole.lean`, `OneHoleCARProjection.lean` | `CoelestisTest/CondensedMatter/NagaokaOneHole.lean`, `OneHoleCARProjection.lean` | Proved local encoding and occupation facts. Full CAR projection assembly is still only the stated finite model scope. |
| CD-11 sign and configuration graph | `CD-56.1`, `CD-56.2` and supporting spin/configuration results | `OneHoleFockSign.lean`, `OneHoleConfigurationGraph.lean`, `OneHoleSpinLift.lean`, `OneHoleSaturatedSpinSector.lean`, `OneHoleSectorGroundRay.lean`, `OneHoleConnectedGroundState.lean` | matching files under `Coelestis/CondensedMatter/` | matching files under `CoelestisTest/CondensedMatter/` | Proved under explicit connectivity and real-amplitude hypotheses. General lattice connectivity and complex uniqueness remain open. |
| CD-11 complete-positive specialization | `CD-94.1` `nagaoka_complete_positive_graph_ground_state` | `CoelestisStatements/CondensedMatter/NagaokaCompleteGraphAssembly.lean` | `Coelestis/CondensedMatter/NagaokaCompleteGraphAssembly.lean` | `CoelestisTest/CondensedMatter/NagaokaCompleteGraphAssembly.lean` | Complete positive graph discharges configuration connectivity. It still does not identify the full CAR spin operator or prove the unrestricted Nagaoka theorem. |
| CD-11 parent assembly | `nagaoka_one_hole_ground_state` | `CoelestisStatements/CondensedMatter/NagaokaOneHole.lean` | `Coelestis/CondensedMatter/NagaokaOneHole.lean` | `CoelestisTest/CondensedMatter/NagaokaOneHole.lean` | Assembly exists and is locally proved, but catalogue parent remains `proved-partial` because the scope exclusions above are substantive. Upgrade requires a named conditional finite version, review, catalogue metadata, full build, comparator, and source checks. |
| PS-11 finite tube walk | `tubeExitMean_iff`, `tubeExitMean_midpoint_rouse`, `tube_truncatedMean_tendsto` | `FixedTubeAbsorption.lean`, `TubeTruncatedHorizon.lean` | matching files under `Coelestis/SoftMatter/` | matching files under `CoelestisTest/SoftMatter/` | Finite absorbing-walk and midpoint exit equations are available. They do not derive the polymer renewal prescription. |
| PS-11 survival and renewal auxiliaries | `PS-139.1`, `PS-139.2`, `PS-124.1`, `tube_renewal_reward_rate`, `reptation_long_time_inverse_square` | `TubeSurvivalMode.lean`, `TubeNetDiffusivity.lean`, `ReptationRenewalRate.lean` | matching files under `Coelestis/SoftMatter/` | matching files under `CoelestisTest/SoftMatter/` | Auxiliary mode bounds and renewal identities are proved under their own probability assumptions. Their physical interpretation remains conditional. |
| PS-11 scaling assembly | `reptation_cubic_and_inverse_square`, `PS-144.1` / `fixed_tube_renewal_model` | `ReptationScalingAssembly.lean`, `FixedTubeRenewalModel.lean` | matching files under `Coelestis/SoftMatter/` | matching files under `CoelestisTest/SoftMatter/` | Exact `N^3` and `N^-2` identities close the prescribed model. The statement test is an application test, while the assembly test is only `True`; add stronger non-vacuity/known-answer coverage before treating the route as fully admitted. |
| PS-11 parent assembly | `ReptationExitTime.reptation_exit_diffusivity` | `CoelestisStatements/SoftMatter/ReptationExitTime.lean` | `Coelestis/SoftMatter/ReptationExitTime.lean` | `CoelestisTest/SoftMatter/ReptationExitTime.lean` | Core theorem is proved with exit and covariance as hypotheses. Upgrade gate is a reviewed, explicitly named prescribed-renewal child or parent scope, plus stronger tests and comparator verification. |
| PS-21 Baxter core | `PS-119.1`, `percusYevick_baxter_coefficients`, `percusYevick_baxter_core` | `PercusYevickBaxterCore.lean`, `PercusYevickBaxterCoreODE.lean` | matching files under `Coelestis/SoftMatter/` | matching files under `CoelestisTest/SoftMatter/` | Core polynomial and factor equations are proved from supplied equations. Closure validity and OZ derivation are not proved. |
| PS-21 compressibility | `PS-103.1`, `PS-106.1` | `PercusYevickCompressibility.lean`, `PercusYevickCoreMoment.lean` | matching files under `Coelestis/SoftMatter/` | matching files under `CoelestisTest/SoftMatter/` | Reduced pressure derivative and inverse compressibility are proved below close packing. Virial route is absent. |
| PS-21 parent assembly | `PS-143.1` `percusYevick_parent_core_and_compressibility` | `CoelestisStatements/SoftMatter/PercusYevickParentAssembly.lean` | `Coelestis/SoftMatter/PercusYevickParentAssembly.lean` | `CoelestisTest/SoftMatter/PercusYevickParentAssembly.lean` | Algebraic assembly is present and locally proved. The current test is only `example : True`, so admission needs a non-vacuity/known-answer test, human review, full Lake build, comparator, and explicit catalogue scope. |

## Upgrade gates

For each parent, promotion requires all rows in the selected finite scope to
have matching statement, proof, and meaningful tests. The catalogue must name
the conditional or prescribed version and retain the uncovered physical theory
as partial. The required checks are `python3 scripts/check_catalog.py`, the
relevant statement/test and proof builds, `lake build`, and
`python3 scripts/comparator.py --run` in the required sandbox. Source and
provenance fields must be checked before changing status. A local proof or a
`proved` child alone does not satisfy the parent upgrade gate.
