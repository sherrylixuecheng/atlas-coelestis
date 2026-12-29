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
  have hA : ∀ t, du (φ t) * dφ t = -(r t ^ 2)⁻¹ * dr t := by
    intro t
    have h1 := (hu (φ t)).comp t (hφ t)
    have h2 := (hasDerivAt_inv (hrPos t).ne').comp t (hr t)
    have h3 : u ∘ φ = (fun y : ℝ => y⁻¹) ∘ r := funext hOrbit
    rw [h3] at h1
    exact h1.unique h2
  have hB : ∀ t, du (φ t) * L = -dr t := by
    intro t
    have hinv : (r t ^ 2)⁻¹ * r t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hrPos t).ne')
    linear_combination (-du (φ t)) * hAngular t + r t ^ 2 * hA t - dr t * hinv
  have hG : ∀ t, L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t))) = E ^ 2 := by
    intro t
    have h1 : L ^ 2 * (du (φ t) * du (φ t)) = dr t ^ 2 := by
      linear_combination (du (φ t) * L - dr t) * hB t
    rw [h1, hEnergy t, hOrbit t]
    ring
  have hw : HasDerivAt (fun t => u (φ t)) (du (φ τ) * dφ τ) τ := (hu (φ τ)).comp τ (hφ τ)
  have hv : HasDerivAt (fun t => du (φ t)) (ddu (φ τ) * dφ τ) τ := (hdu (φ τ)).comp τ (hφ τ)
  have hTot := ((hv.mul hv).const_mul (L ^ 2)).add
    (((hw.const_mul (2 * M)).const_sub 1).mul (((hw.mul hw).const_mul (L ^ 2)).const_add κ))
  have hFun : (fun t => L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t)))) = fun _ => E ^ 2 :=
    funext hG
  have h0 : HasDerivAt (fun t => L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t)))) 0 τ := by
    rw [hFun]
    exact hasDerivAt_const _ _
  have hEq := hTot.unique h0
  simp only [Pi.mul_apply] at hEq
  have hdu0 : du (φ τ) ≠ 0 := by
    intro hZero
    apply hTurn
    have hBt := hB τ
    rw [hZero, zero_mul] at hBt
    linarith
  have hdφ0 : dφ τ ≠ 0 := by
    intro hZero
    apply hL
    rw [← hAngular τ, hZero, mul_zero]
  have hX : L ^ 2 * (ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2) - κ * M = 0 := by
    have hProd : (2 * du (φ τ) * dφ τ) *
        (L ^ 2 * (ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2) - κ * M) = 0 := by
      linear_combination hEq
    rcases mul_eq_zero.mp hProd with hFirst | hSecond
    · exact absurd hFirst (mul_ne_zero (mul_ne_zero two_ne_zero hdu0) hdφ0)
    · exact hSecond
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hκ : κ * M / L ^ 2 = ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2 := by
    rw [div_eq_iff hL2]
    linear_combination -hX
  rw [hκ]
  ring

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
  have h := schwarzschild_orbit_equation M L E 0 hL r φ dr dφ u du ddu hrPos hr hφ hu hdu hOrbit
    hAngular (fun t => by rw [zero_add]; exact hEnergy t) τ hTurn
  rw [h]
  ring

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

private lemma apsidal_rad_pos (ε e : ℝ) (hε : 0 ≤ ε) (he : 0 ≤ e) (hεe : ε * (3 + e) < 1)
    (χ : ℝ) : 0 < 1 - ε * (3 - e * Real.cos χ) := by
  have h1 : -e ≤ e * Real.cos χ := by nlinarith [Real.neg_one_le_cos χ]
  have h2 : ε * (3 - e * Real.cos χ) ≤ ε * (3 + e) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

private lemma apsidal_rad_le (ε e : ℝ) (hε : 0 ≤ ε) (he : 0 ≤ e) (χ : ℝ) :
    1 - ε * (3 - e * Real.cos χ) ≤ 1 + ε * e := by
  have h1 : e * Real.cos χ ≤ e := by nlinarith [Real.cos_le_one χ]
  have h2 : ε * (-e) ≤ ε * (3 - e * Real.cos χ) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

/-- For a continuous `f` symmetric under `x ↦ 2π − x`, `∫₀^{2π} f = 2 ∫₀^π f`. -/
private lemma integral_two_pi_of_reflect (f : ℝ → ℝ) (hf : Continuous f)
    (hs : ∀ x, f (2 * π - x) = f x) :
    ∫ x in (0:ℝ)..2 * π, f x = 2 * ∫ x in (0:ℝ)..π, f x := by
  have hsplit := integral_add_adjacent_intervals (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    (hf.intervalIntegrable (μ := MeasureTheory.volume) π (2 * π))
  have hrefl : ∫ x in π..2 * π, f x = ∫ x in (0:ℝ)..π, f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π) f (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ => hs x
  rw [← hsplit, hrefl]
  ring

/-- The explicit bound orbit `u = (1 − e cos χ)/p`, with the anomaly `χ(φ)` the inverse of the
quadrature `φ = ∫₀^χ dψ / √(1 − (2M/p)(3 − e cos ψ))`, solves the orbit equation. -/
private lemma apsidal_candidate (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p)
    (he : 0 < e) (hStab : 2 * M * (3 + e) < p)
    (hL : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2) :
    ∃ v dv : ℝ → ℝ, (∀ φ, HasDerivAt v (dv φ) φ) ∧
      (∀ φ, HasDerivAt dv (M / L ^ 2 + 3 * M * v φ ^ 2 - v φ) φ) ∧
      v 0 = (1 - e) / p ∧ dv 0 = 0 ∧
      (∀ φ, v (φ + (∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ)))) = v φ) ∧
      (∀ φ ∈ Ioo 0 (∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))), (1 - e) / p < v φ) ∧
      v ((∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))) / 2) = (1 + e) / p ∧
      (∀ φ, v φ ∈ Icc ((1 - e) / p) ((1 + e) / p)) := by
  set Φ := (∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))) with hΦdef
  -- the radicand and the integrand
  set ε : ℝ := 2 * M / p with hεdef
  have hε : 0 ≤ ε := by positivity
  have hεe : ε * (3 + e) < 1 := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_one hp]; linarith
  set R : ℝ → ℝ := fun χ => 1 - ε * (3 - e * Real.cos χ) with hRdef
  have hRpos : ∀ χ, 0 < R χ := apsidal_rad_pos ε e hε he.le hεe
  set f : ℝ → ℝ := fun χ => 1 / √(R χ) with hfdef
  have hfpos : ∀ χ, 0 < f χ := fun χ => by
    simp only [hfdef]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (hRpos χ))
  have hRc : Continuous R := by simp only [hRdef]; fun_prop
  have hfc : Continuous f :=
    continuous_const.div (Real.continuous_sqrt.comp hRc)
      (fun χ => (Real.sqrt_pos.mpr (hRpos χ)).ne')
  have hfper : ∀ χ, f (χ + 2 * π) = f χ := fun χ => by
    simp only [hfdef, hRdef, Real.cos_add_two_pi]
  have hfrefl : ∀ χ, f (2 * π - χ) = f χ := fun χ => by
    simp only [hfdef, hRdef, Real.cos_two_pi_sub]
  have hΦ : Φ = ∫ χ in (0:ℝ)..2 * π, f χ := rfl
  have hhalf : Φ = 2 * ∫ χ in (0:ℝ)..π, f χ := by
    rw [hΦ]; exact integral_two_pi_of_reflect f hfc hfrefl
  -- the angle as a function of the anomaly
  set F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t with hFdef
  have hFd : ∀ x, HasDerivAt F (f x) x := fun x =>
    (hfc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFmono : StrictMono F := strictMono_of_hasDerivAt_pos hFd hfpos
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hFd x).continuousAt
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hFshift : ∀ x, F (x + 2 * π) = F x + Φ := by
    intro x
    simp only [hFdef]
    rw [← integral_add_adjacent_intervals (hfc.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) x (x + 2 * π))]
    congr 1
    rw [hΦ, Function.Periodic.intervalIntegral_add_eq (fun χ => hfper χ) x 0, zero_add]
  -- lower bound of the integrand and surjectivity
  set c : ℝ := 1 / √(1 + ε * e) with hcdef
  have hc : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hfc_ge : ∀ χ, c ≤ f χ := fun χ => by
    simp only [hcdef, hfdef]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hRpos χ))
      (Real.sqrt_le_sqrt (apsidal_rad_le ε e hε he.le χ))
  have hFge : ∀ x, 0 ≤ x → c * x ≤ F x := by
    intro x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (fun χ _ => hfc_ge χ)
    simpa [mul_comm] using h
  have hFle : ∀ x, x ≤ 0 → F x ≤ c * x := by
    intro x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) x 0) (fun χ _ => hfc_ge χ)
    simp only [hFdef]
    rw [intervalIntegral.integral_symm]
    simp at h
    nlinarith
  have hFtop : Tendsto F atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hFge)
      (tendsto_id.const_mul_atTop hc)
  have hFbot : Tendsto F atBot atBot :=
    tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono hFle)
      (tendsto_id.const_mul_atBot hc)
  have hFsurj : Function.Surjective F := hFc.surjective hFtop hFbot
  set E := StrictMono.orderIsoOfSurjective F hFmono hFsurj
  set χ : ℝ → ℝ := fun φ => E.symm φ with hχdef
  have hFχ : ∀ φ, F (χ φ) = φ := fun φ =>
    StrictMono.orderIsoOfSurjective_self_symm_apply F hFmono hFsurj φ
  have hχc : Continuous χ := E.symm.continuous
  have hχmono : StrictMono χ := E.symm.strictMono
  have hχd : ∀ φ, HasDerivAt χ (√(R (χ φ))) φ := by
    intro φ
    have h := HasDerivAt.of_local_left_inverse hχc.continuousAt (hFd (χ φ)) (hfpos _).ne'
      (Eventually.of_forall hFχ)
    simpa [hfdef] using h
  have hχ0 : χ 0 = 0 := hFmono.injective (by rw [hFχ, hF0])
  have hχshift : ∀ φ, χ (φ + Φ) = χ φ + 2 * π := fun φ =>
    hFmono.injective (by rw [hFχ, hFshift, hFχ])
  have hχΦ : χ Φ = 2 * π := by simpa [hχ0] using hχshift 0
  have hχhalf : χ (Φ / 2) = π := by
    apply hFmono.injective
    rw [hFχ, hhalf]
    simp [hFdef]
  -- the candidate solution
  set v : ℝ → ℝ := fun φ => (1 - e * Real.cos (χ φ)) / p with hvdef
  set dv : ℝ → ℝ := fun φ => e * Real.sin (χ φ) * √(R (χ φ)) / p with hdvdef
  have hvd : ∀ φ, HasDerivAt v (dv φ) φ := by
    intro φ
    have h : HasDerivAt (fun t => (1 - e * Real.cos (χ t)) / p)
        ((-(e * (-Real.sin (χ φ) * √(R (χ φ))))) / p) φ :=
      ((((Real.hasDerivAt_cos (χ φ)).comp φ (hχd φ)).const_mul e).const_sub 1).div_const p
    refine h.congr_deriv ?_
    simp only [hdvdef]
    ring
  have hdvd : ∀ φ, HasDerivAt dv (M / L ^ 2 + 3 * M * v φ ^ 2 - v φ) φ := by
    intro φ
    set q : ℝ := √(R (χ φ)) with hqdef
    have hq0 : q ≠ 0 := (Real.sqrt_pos.mpr (hRpos _)).ne'
    have hqq : q * q = R (χ φ) := Real.mul_self_sqrt (hRpos _).le
    have hsin : HasDerivAt (fun t => Real.sin (χ t)) (Real.cos (χ φ) * q) φ :=
      (Real.hasDerivAt_sin (χ φ)).comp φ (hχd φ)
    have hcos : HasDerivAt (fun t => Real.cos (χ t)) (-Real.sin (χ φ) * q) φ :=
      (Real.hasDerivAt_cos (χ φ)).comp φ (hχd φ)
    have hR : HasDerivAt (fun t => R (χ t)) (-(ε * e * Real.sin (χ φ) * q)) φ := by
      have h := ((hcos.const_mul e).const_sub 3).const_mul ε |>.const_sub 1
      convert h using 1
      ring
    have hsq : HasDerivAt (fun t => √(R (χ t))) (-(ε * e * Real.sin (χ φ)) / 2) φ := by
      have h := hR.sqrt (hRpos _).ne'
      convert h using 1
      rw [← hqdef]
      field_simp
    have h := ((hsin.const_mul e).mul hsq).div_const p
    convert h using 1
    have hsc : Real.sin (χ φ) ^ 2 = 1 - Real.cos (χ φ) ^ 2 := by
      rw [← Real.sin_sq_add_cos_sq (χ φ)]; ring
    have key : e * (Real.cos (χ φ) * q) * q + e * Real.sin (χ φ) *
        (-(ε * e * Real.sin (χ φ)) / 2) =
        e * Real.cos (χ φ) * (1 - ε * (3 - e * Real.cos (χ φ))) -
          ε * e ^ 2 / 2 * (1 - Real.cos (χ φ) ^ 2) := by
      linear_combination e * Real.cos (χ φ) * hqq - (ε * e ^ 2 / 2) * hsc
    simp only [hvdef]
    rw [← hqdef, key, hL, hεdef]
    field_simp
    ring
  have hvbound : ∀ φ, v φ ∈ Icc ((1 - e) / p) ((1 + e) / p) := by
    intro φ
    simp only [hvdef]
    refine ⟨div_le_div_of_nonneg_right ?_ hp.le, div_le_div_of_nonneg_right ?_ hp.le⟩
    · nlinarith [Real.cos_le_one (χ φ)]
    · nlinarith [Real.neg_one_le_cos (χ φ)]
  refine ⟨v, dv, hvd, hdvd, ?_, ?_, ?_, ?_, ?_, hvbound⟩
  · simp [hvdef, hχ0]
  · simp [hdvdef, hχ0]
  · intro φ
    simp only [hvdef, hχshift, Real.cos_add_two_pi]
  · intro φ hφ
    have h0 : 0 < χ φ := by rw [← hχ0]; exact hχmono hφ.1
    have h2 : χ φ < 2 * π := by rw [← hχΦ]; exact hχmono hφ.2
    have hcos : Real.cos (χ φ) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp h1
      linarith
    simp only [hvdef]
    exact div_lt_div_of_pos_right (by nlinarith) hp
  · simp only [hvdef, hχhalf, Real.cos_pi]
    ring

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
  intro Φ
  obtain ⟨v, dv, hvd, hdvd, hv0, hdv0, hvper, hvIoo, hvhalf, hvbound⟩ :=
    apsidal_candidate M p e L hM hp he hStab hL
  -- energy integral and confinement of u
  set K : ℝ := M / L ^ 2 with hKdef
  set u₁ : ℝ := (1 + e) / p
  set u₂ : ℝ := (1 - e) / p
  set u₃ : ℝ := 1 / (2 * M) - 2 / p
  set V : ℝ → ℝ := fun x => x ^ 2 - 2 * K * x - 2 * M * x ^ 3 with hVdef
  have hfactor : ∀ x, V u₂ - V x = 2 * M * (x - u₂) * (x - u₁) * (x - u₃) := by
    intro x
    simp only [hVdef, hL, u₁, u₂, u₃]
    field_simp
    ring
  have hEnergy : ∀ φ, du φ ^ 2 = V u₂ - V (u φ) := by
    set D : ℝ → ℝ := fun φ => du φ ^ 2 + V (u φ) with hDdef
    have hDd : ∀ φ, HasDerivAt D 0 φ := by
      intro φ
      have h := ((hdu φ).pow 2).add ((((hu φ).pow 2).sub
        (((hu φ).const_mul (2 * K)))).sub (((hu φ).pow 3).const_mul (2 * M)))
      convert h using 1
      simp only [hKdef]
      push_cast
      ring
    have hconst := is_const_of_deriv_eq_zero (fun φ => (hDd φ).differentiableAt)
      (fun φ => (hDd φ).deriv)
    intro φ
    have h := hconst φ 0
    simp only [hDdef, hApoTurn, hApo] at h
    linarith
  have hu21 : u₂ < u₁ := by
    simp only [u₁, u₂]; exact div_lt_div_of_pos_right (by linarith) hp
  have hu13 : u₁ < u₃ := by
    simp only [u₁, u₃]
    rw [lt_sub_iff_add_lt, ← add_div, div_lt_div_iff₀ hp (by positivity)]
    linarith
  have hneg_mid : ∀ x, u₁ < x → x < u₃ → V u₂ - V x < 0 := by
    intro x h1 h3
    rw [hfactor]
    have : 0 < (x - u₂) * (x - u₁) := mul_pos (by linarith) (by linarith)
    have : (x - u₂) * (x - u₁) * (x - u₃) < 0 := mul_neg_of_pos_of_neg this (by linarith)
    nlinarith
  have hneg_low : ∀ x, x < u₂ → V u₂ - V x < 0 := by
    intro x h2
    rw [hfactor]
    have : 0 < (x - u₂) * (x - u₁) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have : (x - u₂) * (x - u₁) * (x - u₃) < 0 := mul_neg_of_pos_of_neg this (by linarith)
    nlinarith
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun φ => (hu φ).continuousAt
  have hubound : ∀ φ, u φ ∈ Icc u₂ u₁ := by
    intro φ
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have := hneg_low (u φ) (not_le.mp hlt)
      nlinarith [hEnergy φ, sq_nonneg (du φ)]
    · by_contra hgt
      have hgt := not_le.mp hgt
      rcases lt_or_ge (u φ) u₃ with h3 | h3
      · have := hneg_mid (u φ) hgt h3
        nlinarith [hEnergy φ, sq_nonneg (du φ)]
      · set y : ℝ := (u₁ + u₃) / 2
        have hy : y ∈ uIcc (u 0) (u φ) := by
          rw [uIcc_of_le (by rw [hApo]; linarith)]
          exact ⟨by rw [hApo]; simp only [y]; linarith, by simp only [y]; linarith⟩
        obtain ⟨ψ, -, hψ⟩ := intermediate_value_uIcc huc.continuousOn hy
        have := hneg_mid y (by simp only [y]; linarith) (by simp only [y]; linarith)
        rw [← hψ] at this
        nlinarith [hEnergy ψ, sq_nonneg (du ψ)]
  -- uniqueness for the orbit equation as a first-order system
  set G : ℝ × ℝ → ℝ × ℝ := fun y => (y.2, K + 3 * M * y.1 ^ 2 - y.1) with hGdef
  set S : Set (ℝ × ℝ) := Icc u₂ u₁ ×ˢ univ
  set B : ℝ := 6 * M * (|u₂| + |u₁|) + 1
  have hB : 0 ≤ B := by positivity
  have hgLip : LipschitzOnWith B.toNNReal (fun x : ℝ => K + 3 * M * x ^ 2 - x) (Icc u₂ u₁) := by
    apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun x => 6 * M * x - 1)
      (convex_Icc _ _)
    · intro x _
      have h : HasDerivAt (fun x : ℝ => K + 3 * M * x ^ 2 - x) (3 * M * (↑2 * x ^ (2 - 1)) - 1) x :=
        (((hasDerivAt_pow 2 x).const_mul (3 * M)).const_add K).sub (hasDerivAt_id' x)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      push_cast; ring
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hB]
      have hx1 : |x| ≤ |u₂| + |u₁| := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0]
          linarith [le_abs_self u₁, abs_nonneg u₂, hx.2]
        · rw [abs_of_nonpos h0]
          linarith [neg_abs_le u₂, abs_nonneg u₁, hx.1]
      calc |6 * M * x - 1| ≤ |6 * M * x| + |(1:ℝ)| := abs_sub _ _
        _ = 6 * M * |x| + 1 := by rw [abs_mul, abs_of_pos (by positivity), abs_one]
        _ ≤ B := by simp only [B]; nlinarith
  have hGLip : LipschitzOnWith (max 1 (B.toNNReal * 1)) G S := by
    have h1 : LipschitzOnWith 1 (fun y : ℝ × ℝ => y.2) S :=
      LipschitzWith.prod_snd.lipschitzOnWith
    have h2 : LipschitzOnWith (B.toNNReal * 1) (fun y : ℝ × ℝ => K + 3 * M * y.1 ^ 2 - y.1) S :=
      hgLip.comp LipschitzWith.prod_fst.lipschitzOnWith (fun y hy => hy.1)
    exact h1.prodMk h2
  have hY : ∀ t, HasDerivAt (fun t => (u t, du t)) (G (u t, du t)) t ∧ (u t, du t) ∈ S :=
    fun t => ⟨(hu t).prodMk (hdu t), ⟨hubound t, mem_univ _⟩⟩
  have hZ : ∀ t, HasDerivAt (fun t => (v t, dv t)) (G (v t, dv t)) t ∧ (v t, dv t) ∈ S :=
    fun t => ⟨(hvd t).prodMk (hdvd t), ⟨hvbound t, mem_univ _⟩⟩
  have hinit : (u 0, du 0) = (v 0, dv 0) := by
    rw [hApo, hApoTurn, hv0, hdv0]
  have hYZ := ODE_solution_unique_univ (v := fun _ => G) (s := fun _ => S)
    (fun _ => hGLip) hY hZ hinit
  have huv : ∀ φ, u φ = v φ := fun φ => congrArg Prod.fst (congrFun hYZ φ)
  -- conclusions
  refine ⟨fun φ => by rw [huv, huv]; exact hvper φ, fun φ hφ => by rw [huv]; exact hvIoo φ hφ,
    by rw [huv]; exact hvhalf, fun φ => by rw [huv]; exact hvbound φ, ?_⟩
  have hfc : Continuous fun χ : ℝ => 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ)) := by
    have hpos := apsidal_rad_pos (2 * M / p) e (by positivity) he.le
      (by rw [div_mul_eq_mul_div, div_lt_one hp]; linarith)
    exact continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      (fun χ => (Real.sqrt_pos.mpr (hpos χ)).ne')
  have hΦ2 : Φ = 2 * ∫ χ in (0:ℝ)..π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ)) :=
    integral_two_pi_of_reflect _ hfc (fun χ => by simp only [Real.cos_two_pi_sub])
  rw [hΦ2]

/-- Existence of the bound orbit: for the same parameters the orbit equation has a solution with
an apoapsis `u = (1 − e)/p`, `u′ = 0` at `φ = 0`. -/
theorem schwarzschild_apsidal_orbit_exists (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p)
    (he : 0 < e) (hStab : 2 * M * (3 + e) < p)
    (hL : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2) :
    ∃ u du : ℝ → ℝ, (∀ φ, HasDerivAt u (du φ) φ) ∧
      (∀ φ, HasDerivAt du (M / L ^ 2 + 3 * M * u φ ^ 2 - u φ) φ) ∧
      u 0 = (1 - e) / p ∧ du 0 = 0 := by
  obtain ⟨v, dv, hvd, hdvd, hv0, hdv0, -⟩ := apsidal_candidate M p e L hM hp he hStab hL
  exact ⟨v, dv, hvd, hdvd, hv0, hdv0⟩

end ApsidalAngle

end Coelestis.GeneralRelativity
