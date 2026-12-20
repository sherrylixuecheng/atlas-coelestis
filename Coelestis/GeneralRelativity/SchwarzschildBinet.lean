import Coelestis.GeneralRelativity.KillingOrbits
import Coelestis.GeneralRelativity.SchwarzschildOrbitEquation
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
  have hComp : ∀ t, ∀ i, HasDerivAt (fun s ↦ q s i) (v t i) t :=
    fun t ↦ hasDerivAt_pi.1 (hVelocity t)
  have hPolar : ∀ t, v t 2 = 0 := by
    intro t
    have h := hComp t 2
    have hc : (fun s ↦ q s 2) = fun _ : ℝ ↦ π / 2 := funext hEquator
    rw [hc] at h
    exact h.unique (hasDerivAt_const t (π / 2))
  have hRad : ∀ t, v t 1 ^ 2 = E ^ 2 - (1 - 2 * M / q t 1) * (κ + L ^ 2 / q t 1 ^ 2) := by
    intro t
    have h := schwarzschild_radial_equation M κ (q t) (v t) (hrPos t).ne' (hHorizon t)
      (hEquator t) (hPolar t) (hNorm t)
    rw [hEnergy t, hAngular t] at h
    unfold schwarzschildVeff at h
    linear_combination h
  have hAng : ∀ t, q t 1 ^ 2 * v t 3 = L := by
    intro t
    have h := hAngular t
    unfold schwarzschildAngularMomentum at h
    rw [hEquator t, Real.sin_pi_div_two] at h
    linear_combination h
  exact schwarzschild_orbit_equation M L E κ hL (fun s ↦ q s 1) (fun s ↦ q s 3)
    (fun s ↦ v s 1) (fun s ↦ v s 3) u du ddu hrPos (fun t ↦ hComp t 1) (fun t ↦ hComp t 3)
    hu hdu hOrbit hAng hRad τ hTurn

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
  have h := schwarzschild_binet_of_radial_equation M 0 E L hL q v u du ddu hrPos hHorizon
    hVelocity hEquator (fun t ↦ (hNorm t).trans neg_zero.symm) hEnergy hAngular hu hdu hOrbit
    τ hTurn
  rw [h]
  ring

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
  have hCons : ∀ t, schwarzschildEnergy M (q t) (v t) = schwarzschildEnergy M (q τ₀) (v τ₀) ∧
      schwarzschildAngularMomentum (q t) (v t) =
        schwarzschildAngularMomentum (q τ₀) (v τ₀) := by
    intro t
    have hc := schwarzschild_energy_angularMomentum_conserved hM (τ₀ := min τ₀ t)
      (τ₁ := max τ₀ t) q v a (fun s _ ↦ hExterior s) (fun s _ ↦ hVelocity s)
      (fun s _ ↦ hAccel s) (fun s _ ↦ hGeodesic s)
    have h0 := hc τ₀ ⟨min_le_left _ _, le_max_left _ _⟩
    have ht := hc t ⟨min_le_right _ _, le_max_right _ _⟩
    exact ⟨ht.1.trans h0.1.symm, ht.2.trans h0.2.symm⟩
  have hrPos : ∀ t, 0 < q t 1 := by
    intro t
    have h2M := (hExterior t).1
    linarith
  have hHorizon : ∀ t, 1 - 2 * M / q t 1 ≠ 0 := by
    intro t
    have h2M := (hExterior t).1
    have hr := hrPos t
    rw [one_sub_div hr.ne']
    exact div_ne_zero (by linarith) hr.ne'
  exact schwarzschild_binet_of_radial_equation M κ _ _ hL q v u du ddu hrPos hHorizon hVelocity
    hEquator hNorm (fun t ↦ (hCons t).1) (fun t ↦ (hCons t).2) hu hdu hOrbit τ hTurn

/-- Circular timelike orbits and the Binet equation: for `L ≠ 0` and `r > 0`, `r` is a critical
point of `V₁` (GR-49.7) iff the constant `u = 1/r` satisfies `u = M/L² + 3Mu²`, the Binet
equation with `u'' = 0`. -/
theorem timelike_circular_iff_binet_constant {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 1 L) r = 0 ↔ r⁻¹ = M / L ^ 2 + 3 * M * r⁻¹ ^ 2 := by
  rw [timelike_circular_iff hr]
  have hra : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hb : L ^ 2 * (L ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hL)
  constructor
  · intro h
    linear_combination (r⁻¹ ^ 2 * (L ^ 2)⁻¹) * h +
      (-r⁻¹ * L ^ 2 * (L ^ 2)⁻¹ + M * (L ^ 2)⁻¹ * (r * r⁻¹ + 1)) * hra +
      (-r⁻¹ + 3 * M * r⁻¹ ^ 2) * hb
  · intro h
    linear_combination L ^ 2 * r ^ 2 * h - L ^ 2 * r * hra + M * r ^ 2 * hb +
      3 * M * L ^ 2 * (r * r⁻¹ + 1) * hra

/-- Circular null orbits and the Binet equation: for `L ≠ 0` and `r > 0`, `r` is a critical
point of `V₀` (GR-49.10) iff the constant `u = 1/r` satisfies `u = 3Mu²`. -/
theorem null_circular_iff_binet_constant {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 0 L) r = 0 ↔ r⁻¹ = 3 * M * r⁻¹ ^ 2 := by
  rw [null_circular_iff hL hr]
  have hra : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  constructor
  · intro h
    linear_combination r⁻¹ ^ 2 * h - r⁻¹ * hra
  · intro h
    linear_combination r ^ 2 * h - r * hra + 3 * M * (r * r⁻¹ + 1) * hra

end Coelestis.GeneralRelativity
