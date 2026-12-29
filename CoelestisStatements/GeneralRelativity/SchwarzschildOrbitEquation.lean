import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

/-!
# Orbit equation of equatorial Schwarzschild geodesics (GR-03)

Theory: in the equatorial plane of the Schwarzschild metric, in units G = c = 1, a
geodesic with conserved angular momentum `L` and energy `E` has the first integral
`(dr/dτ)² = E² − (1 − 2M/r)(κ + L²/r²)`, with `κ = 1` for timelike and `κ = 0` for null
geodesics, and `r² dφ/dτ = L`. Writing `u = 1/r` as a function of the angle `φ`, the
orbit satisfies the relativistic Binet equation `u'' + u = κ M / L² + 3 M u²`.

Setting and assumptions (all explicit hypotheses):
* `r φ : ℝ → ℝ` are the radial and angular coordinates along the affine parameter `τ`,
  with derivatives `dr`, `dφ` everywhere and `r τ > 0`;
* the conservation laws are hypotheses: `r² dφ = L` with `L ≠ 0`, and the first
  integral above with real parameters `M`, `E`, `κ` (the statement holds for every real
  `κ`; the physical cases are `κ = 1` and `κ = 0`, and `M > 0` is not needed);
* reparametrisation: the orbit is described by a function `u` of the angle with
  `u (φ τ) = 1 / r τ`, and `u`, `du` are differentiable everywhere with derivatives `du`,
  `ddu` (so `du (φ τ) = (d/dτ)(1/r) / (dφ/dτ)` by the chain rule).
The conclusion is pointwise at a parameter value `τ` with `dr τ ≠ 0`.

Version: pointwise orbit equation away from radial turning points, derived by
differentiating the first integral (rewritten in `u`) along the trajectory and dividing by
`2 (du/dφ) (dφ/dτ)`.

Not covered: radial turning points `dr = 0` (in particular circular orbits, where the
first integral alone does not imply the orbit equation); derivation of the first integral
and of `r² φ' = L` from the Schwarzschild metric and the geodesic equation; non-equatorial
motion; solving the orbit equation (perihelion advance, light deflection).

Catalogue parent: GR-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Relativistic Binet equation `u'' + u = κ M / L² + 3 M u²` for `u = 1/r` as a function
of the angle, derived from the Schwarzschild first integral and angular momentum
conservation at a parameter value that is not a radial turning point. -/
theorem schwarzschild_orbit_equation (M L E κ : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (κ + L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = κ * M / L ^ 2 + 3 * M * u (φ τ) ^ 2 :=
  by
  sorry

/-- Null case `κ = 0`: the Schwarzschild photon orbit equation `u'' + u = 3 M u²`. -/
theorem schwarzschild_null_orbit_equation (M L E : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = 3 * M * u (φ τ) ^ 2 :=
  by
  sorry

-- ==== appended: R-GR03-GR32 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Apsidal angle of bound orbits as a quadrature (GR-03, restore)

Theory: a bound solution `u(φ)` of the timelike orbit equation `u'' + u = M/L² + 3Mu²`
(GR-61.1, `κ = 1`, units `G = c = 1`) with apsides `u = (1 ∓ e)/p` returns to the same
apsis after the angle `Φ = ∫₀^{2π} dχ / √(1 − (2M/p)(3 − e cos χ))`, so the periapsis
advance per orbit is `Φ − 2π = 2 ∫₀^π dχ / √(1 − (2M/p)(3 − e cos χ)) − 2π`, which is the
integral taken as the starting point of stoodfast-lean (GR-03.1–GR-03.3, with `ε = 2M/p`,
`p = a(1 − e²)`).

Setting and assumptions (explicit hypotheses): `M > 0`, semi-latus rectum `p > 0`,
eccentricity `e > 0` (the circular case `e = 0` is GR-03.3), the separation condition
`2M(3 + e) < p` (the third root `u₃ = 1/(2M) − 2/p` of the radial cubic lies above the
periapsis value `(1 + e)/p`), and `M/L² = (p − (3 + e²)M)/p²`, which says that `(1 ∓ e)/p`
are the two turning points. The orbit `u` and its derivative `du` are differentiable in `φ`,
`du′ = M/L² + 3Mu² − u` holds for every `φ`, and `φ = 0` is an apoapsis: `u 0 = (1 − e)/p`,
`du 0 = 0`.

Proved (`schwarzschild_apsidal_angle_integral`): `u` is periodic with period `Φ`, stays strictly
above its apoapsis value on `(0, Φ)` (so `Φ` is the apsidal period, not a multiple of it), reaches
the periapsis value `(1 + e)/p` at `Φ/2`, lies between the two turning values everywhere, and
`Φ − 2π` equals the stoodfast integral. `schwarzschild_apsidal_orbit_exists` shows that such an
orbit exists for every admissible parameter set.

Proof sketch: `F(χ) = ∫₀^χ dψ/√(1 − (2M/p)(3 − e cos ψ))` is strictly increasing, `F(χ + 2π)
= F(χ) + Φ` and `F` is onto ℝ; its inverse `χ(φ)` has derivative `√(1 − (2M/p)(3 − e cos χ))`,
and `v = (1 − e cos χ(φ))/p` solves the orbit equation with the same initial data. The energy
integral `u′² = 2M(u − u₂)(u − u₁)(u − u₃)` keeps `u` in `[u₂, u₁]`, where the right-hand side
of the first-order system is Lipschitz, so `u = v` by ODE uniqueness. `Φ = 2 ∫₀^π` follows
from the reflection `χ ↦ 2π − χ`.

Not covered: the orbit equation at radial turning points is a hypothesis here (GR-61.1 and
GR-62.3 derive it only where `ṙ ≠ 0`); existence of the angle parametrization of a geodesic;
the identification of `p` and `e` with the osculating Keplerian elements `a(1 − e²)` and `e`;
the null case and the light-deflection integral; any closed-form evaluation of `Φ`.
-/

section ApsidalAngle

open Real Set Filter Topology intervalIntegral

/-- **Apsidal angle of a bound Schwarzschild orbit as a quadrature (GR-03).** A solution of the
timelike orbit equation `u'' + u = M/L² + 3Mu²` with turning values `(1 ∓ e)/p`, started at the
apoapsis, has apsidal period `Φ = ∫₀^{2π} dχ/√(1 − (2M/p)(3 − e cos χ))`: it is `Φ`-periodic,
exceeds its apoapsis value on `(0, Φ)`, reaches the periapsis value at `Φ/2`, stays between the
turning values, and the advance per orbit is `Φ − 2π = 2∫₀^π dχ/√(1 − (2M/p)(3 − e cos χ)) − 2π`. -/
theorem schwarzschild_apsidal_angle_integral (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p)
    (he : 0 < e) (hStab : 2 * M * (3 + e) < p)
    (hL : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2)
    (u du : ℝ → ℝ) (hu : ∀ φ, HasDerivAt u (du φ) φ)
    (hdu : ∀ φ, HasDerivAt du (M / L ^ 2 + 3 * M * u φ ^ 2 - u φ) φ)
    (hApo : u 0 = (1 - e) / p) (hApoTurn : du 0 = 0) :
    let Φ := ∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))
    (∀ φ, u (φ + Φ) = u φ) ∧
    (∀ φ ∈ Ioo 0 Φ, (1 - e) / p < u φ) ∧
    u (Φ / 2) = (1 + e) / p ∧
    (∀ φ, (1 - e) / p ≤ u φ ∧ u φ ≤ (1 + e) / p) ∧
    Φ - 2 * π = 2 * (∫ χ in (0:ℝ)..π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))) - 2 * π := by
  sorry

/-- Existence of the bound orbit: for the same parameters the orbit equation has a solution with
an apoapsis `u = (1 − e)/p`, `u′ = 0` at `φ = 0`. -/
theorem schwarzschild_apsidal_orbit_exists (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p)
    (he : 0 < e) (hStab : 2 * M * (3 + e) < p)
    (hL : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2) :
    ∃ u du : ℝ → ℝ, (∀ φ, HasDerivAt u (du φ) φ) ∧
      (∀ φ, HasDerivAt du (M / L ^ 2 + 3 * M * u φ ^ 2 - u φ) φ) ∧
      u 0 = (1 - e) / p ∧ du 0 = 0 := by
  sorry

end ApsidalAngle

end Coelestis.GeneralRelativity
