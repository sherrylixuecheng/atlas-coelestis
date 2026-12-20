import CoelestisStatements.GeneralRelativity.KillingOrbits
import CoelestisStatements.GeneralRelativity.SchwarzschildOrbitEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Relativistic Binet equation from the Schwarzschild Killing charges (GR-49 extension)

Theory: in the equatorial plane of the Schwarzschild exterior (units `G = c = 1`), the
reciprocal radius `u = 1/r`, written as a function of the azimuth `φ`, satisfies the
relativistic Binet equation `u'' + u = κ M / L² + 3 M u²`: `u'' + u = M/L² + 3Mu²` for
timelike geodesics in proper time (`κ = 1`) and `u'' + u = 3Mu²` for null geodesics (`κ = 0`).
Dropping the `3Mu²` term gives the Newtonian Binet equation `u'' + u = M/L²` (CM-11's
inverse-square case); no Lean link to CM-11 is made here.

This module starts from the metric, not from an assumed first integral. It composes GR-49.5
(`schwarzschild_radial_equation`: `ṙ² + V_κ(r) = E²` at an equatorial state with
`g(v, v) = −κ`), GR-49.4 (`schwarzschild_energy_angularMomentum_conserved`: `E` and `L` are
constant along a geodesic) and GR-61.1 (`schwarzschild_orbit_equation`: the Binet equation from
the first integral and `r² φ̇ = L`).

Setting and assumptions (all explicit hypotheses):
* a curve `q : ℝ → (Fin 4 → ℝ)` in Schwarzschild coordinates `(t, r, θ, φ)` with velocity `v`
  (`HasDerivAt q (v τ) τ` for every `τ`), with `r > 0` and `1 − 2M/r ≠ 0` along it
  (`schwarzschild_binet_of_radial_equation`), or in the exterior chart `schU M` with `M > 0`
  (`schwarzschild_binet_of_geodesic`);
* equatorial motion for all parameter values: `θ(τ) = π/2` (the vanishing of `θ̇` is then
  derived; confinement to the plane is assumed, not derived);
* normalization `g(v, v) = −κ` at every `τ`;
* conservation: in `schwarzschild_binet_of_radial_equation` the Killing energy and angular
  momentum are hypotheses `E(τ) = E`, `L(τ) = L` with `L ≠ 0`; in
  `schwarzschild_binet_of_geodesic` they are derived from the lowered geodesic equation
  (with an acceleration `a`) through GR-49.4, with `L = L(τ₀)` at a reference parameter `τ₀`
  and the hypothesis `L(τ₀) ≠ 0`;
* parametrization: the orbit is a function `u` of the angle with `u (φ(τ)) = 1 / r(τ)` for
  every `τ`, where `φ(τ) = q τ 3`, and `u`, `u'` are differentiable everywhere with derivatives
  `du`, `ddu`;
* no radial turning point at the parameter value considered: `ṙ(τ) ≠ 0`. This is where the
  factor `u'` is cancelled: differentiating the first integral in `u` gives
  `2 u' φ̇ (L²(u'' + u − 3Mu²) − κM) = 0`, and `ṙ = −L u'` together with `L ≠ 0` makes
  `u' φ̇ ≠ 0`.

Circular orbits (where `ṙ = 0`) are treated separately and only algebraically:
`timelike_circular_iff_binet_constant` and `null_circular_iff_binet_constant` show that the
critical-point conditions of GR-49.7 and GR-49.10 are equivalent to the constant `u = 1/r`
satisfying `u = M/L² + 3Mu²`, respectively `u = 3Mu²`, i.e. to the constant function solving the
Binet equation with `u'' = 0`.

Version: pointwise orbit equation at a parameter value that is not a radial turning point,
in the equatorial plane, for every real `κ` (physical cases `κ = 1`, `κ = 0`).

Proof sketch: `θ̇ = 0` by uniqueness of the derivative of the constant `θ`; GR-49.5 with the
constant charges gives `ṙ² = E² − (1 − 2M/r)(κ + L²/r²)`; at `θ = π/2` the angular momentum is
`r² φ̇`; GR-61.1 then gives the Binet equation. For the geodesic version, GR-49.4 on the interval
`[min τ₀ τ, max τ₀ τ]` makes the charges at `τ` equal to those at `τ₀`, and `r > 2M > 0` gives
`r > 0` and `1 − 2M/r ≠ 0`. The circular-orbit equivalences are polynomial identities after
multiplying by `L² r²`.

Not covered: radial turning points and a derivation of the Binet equation at circular orbits from
the geodesic equation (only the algebraic consistency with GR-49.7/GR-49.10 is shown);
confinement of geodesics to the equatorial plane; existence of geodesics and of the angle
parametrization `u` (the inverse function `τ ↦ φ` is not constructed); solving the orbit
equation (perihelion advance, light deflection); a formal limit to CM-11.

Catalogue id: GR-62 (extension of GR-49). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.GeneralRelativity

/-- Relativistic Binet equation `u'' + u = κ M / L² + 3 M u²` along an equatorial curve in
Schwarzschild coordinates with `g(v, v) = −κ` and constant Killing charges `E` and `L ≠ 0`, at a
parameter value that is not a radial turning point. -/
theorem schwarzschild_binet_of_radial_equation (M κ E L : ℝ) (hL : L ≠ 0)
    (q v : ℝ → Fin 4 → ℝ) (u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < q τ 1)
    (hHorizon : ∀ τ, 1 - 2 * M / q τ 1 ≠ 0)
    (hVelocity : ∀ τ, HasDerivAt q (v τ) τ)
    (hEquator : ∀ τ, q τ 2 = π / 2)
    (hNorm : ∀ τ, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = -κ)
    (hEnergy : ∀ τ, schwarzschildEnergy M (q τ) (v τ) = E)
    (hAngular : ∀ τ, schwarzschildAngularMomentum (q τ) (v τ) = L)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (q τ 3) = (q τ 1)⁻¹)
    (τ : ℝ) (hTurn : v τ 1 ≠ 0) :
    ddu (q τ 3) + u (q τ 3) = κ * M / L ^ 2 + 3 * M * u (q τ 3) ^ 2 := by
  sorry

/-- Null case `κ = 0` of `schwarzschild_binet_of_radial_equation`: `u'' + u = 3 M u²`. -/
theorem schwarzschild_null_binet_of_radial_equation (M E L : ℝ) (hL : L ≠ 0)
    (q v : ℝ → Fin 4 → ℝ) (u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < q τ 1)
    (hHorizon : ∀ τ, 1 - 2 * M / q τ 1 ≠ 0)
    (hVelocity : ∀ τ, HasDerivAt q (v τ) τ)
    (hEquator : ∀ τ, q τ 2 = π / 2)
    (hNorm : ∀ τ, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = 0)
    (hEnergy : ∀ τ, schwarzschildEnergy M (q τ) (v τ) = E)
    (hAngular : ∀ τ, schwarzschildAngularMomentum (q τ) (v τ) = L)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (q τ 3) = (q τ 1)⁻¹)
    (τ : ℝ) (hTurn : v τ 1 ≠ 0) :
    ddu (q τ 3) + u (q τ 3) = 3 * M * u (q τ 3) ^ 2 := by
  sorry

/-- Relativistic Binet equation along an equatorial geodesic in the Schwarzschild exterior:
the Killing charges are conserved by GR-49.4, and with `L = L(τ₀) ≠ 0`,
`u'' + u = κ M / L² + 3 M u²` at every parameter value that is not a radial turning point. -/
theorem schwarzschild_binet_of_geodesic {M : ℝ} (hM : 0 < M) (κ τ₀ : ℝ)
    (q v a : ℝ → Fin 4 → ℝ) (u du ddu : ℝ → ℝ)
    (hExterior : ∀ τ, q τ ∈ Lightlike.schU M)
    (hVelocity : ∀ τ, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ, ∀ j, HasDerivAt (fun s ↦ v s j) (a τ j) τ)
    (hGeodesic : ∀ τ, IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ))
    (hEquator : ∀ τ, q τ 2 = π / 2)
    (hNorm : ∀ τ, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = -κ)
    (hL : schwarzschildAngularMomentum (q τ₀) (v τ₀) ≠ 0)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (q τ 3) = (q τ 1)⁻¹)
    (τ : ℝ) (hTurn : v τ 1 ≠ 0) :
    ddu (q τ 3) + u (q τ 3) =
      κ * M / schwarzschildAngularMomentum (q τ₀) (v τ₀) ^ 2 + 3 * M * u (q τ 3) ^ 2 := by
  sorry

/-- Circular timelike orbits and the Binet equation: for `L ≠ 0` and `r > 0`, `r` is a critical
point of `V₁` (GR-49.7) iff the constant `u = 1/r` satisfies `u = M/L² + 3Mu²`, the Binet
equation with `u'' = 0`. -/
theorem timelike_circular_iff_binet_constant {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 1 L) r = 0 ↔ r⁻¹ = M / L ^ 2 + 3 * M * r⁻¹ ^ 2 := by
  sorry

/-- Circular null orbits and the Binet equation: for `L ≠ 0` and `r > 0`, `r` is a critical
point of `V₀` (GR-49.10) iff the constant `u = 1/r` satisfies `u = 3Mu²`. -/
theorem null_circular_iff_binet_constant {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 0 L) r = 0 ↔ r⁻¹ = 3 * M * r⁻¹ ^ 2 := by
  sorry

end Coelestis.GeneralRelativity
