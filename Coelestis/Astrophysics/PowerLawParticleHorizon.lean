import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# AC-35 · Particle horizon of a power-law FLRW universe

Theory: in a spatially flat FLRW universe with scale factor `a(t)`, light emitted at the big bang
`t = 0` has travelled by time `t` the comoving distance `χ(t) = ∫₀ᵗ dτ / a(τ)` (units `c = 1`);
the proper particle horizon is `a(t) χ(t)`. For a power-law expansion `a(t) = t^p` (radiation
`p = 1/2`, matter `p = 2/3`) the horizon is finite exactly when `p < 1`.

Setting and assumptions: the scale factor is the model `a(τ) = τ^p` on `τ ≥ 0` (normalization
`a(1) = 1`, `c = 1`); the Friedmann equations are not used. The comoving horizon is the interval
integral `∫ τ in 0..t, 1 / a τ`; its integrability is part of each statement.
Version: flat power-law scale factor, Lebesgue (improper at `τ = 0`) integral.
Results: for `p < 1` and `t > 0`, the integrand is interval-integrable on `[0, t]`, the comoving
horizon is `t^(1-p) / (1-p)` and the proper horizon is `t / (1-p)` (`2t` for radiation, `3t`
for matter). For `p ≥ 1` the integrand is not integrable near `τ = 0`, so no particle horizon
exists (the comoving distance diverges).
Proof sketch: `1 / τ^p = τ^(-p)` for `τ ≥ 0`; Mathlib's `integral_rpow` and
`integrableOn_Ioo_rpow_iff`.
Not covered: non-flat geometries, mixtures of components, the event horizon, Physlib's general
`FLRW.particleHorizon` (which covers the Einstein–de Sitter case `p = 2/3`).
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open MeasureTheory Set

/-- Power-law scale factor `a(τ) = τ^p`. -/
noncomputable def powerLawScale (p τ : ℝ) : ℝ := τ ^ p

/-- Comoving particle horizon `χ(t) = ∫₀ᵗ dτ / a(τ)` of the power-law universe (`c = 1`). -/
noncomputable def powerLawComovingHorizon (p t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, 1 / powerLawScale p τ

private lemma inv_scale_eq {p τ : ℝ} (hτ : 0 ≤ τ) : 1 / powerLawScale p τ = τ ^ (-p) := by
  rw [powerLawScale, Real.rpow_neg hτ, one_div]

/-- Particle horizon for decelerating power-law expansion: for `p < 1` and `t > 0`, `1/a` is
integrable on `[0, t]`, the comoving horizon is `t^(1-p)/(1-p)` and the proper horizon
`a(t) χ(t)` is `t/(1-p)`. -/
theorem power_law_particle_horizon {p t : ℝ} (hp : p < 1) (ht : 0 < t) :
    IntervalIntegrable (fun τ => 1 / powerLawScale p τ) volume 0 t ∧
      powerLawComovingHorizon p t = t ^ (1 - p) / (1 - p) ∧
      powerLawScale p t * powerLawComovingHorizon p t = t / (1 - p) := by
  have hEq : EqOn (fun τ => 1 / powerLawScale p τ) (fun τ => τ ^ (-p)) (uIcc 0 t) := by
    intro τ hτ
    rw [uIcc_of_le ht.le] at hτ
    exact inv_scale_eq hτ.1
  have hInt : IntervalIntegrable (fun τ : ℝ => τ ^ (-p)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : powerLawComovingHorizon p t = t ^ (1 - p) / (1 - p) := by
    unfold powerLawComovingHorizon
    rw [intervalIntegral.integral_congr hEq, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith)]
    rw [show -p + 1 = 1 - p by ring, sub_zero]
  refine ⟨(intervalIntegrable_congr (hEq.mono uIoc_subset_uIcc)).mpr hInt, hval, ?_⟩
  rw [hval, powerLawScale, ← mul_div_assoc, ← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]

/-- No particle horizon for `p ≥ 1`: `1/a` is not integrable on `[0, t]`, so the comoving
distance travelled by light since `τ = 0` diverges. -/
theorem power_law_horizon_diverges {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    ¬ IntervalIntegrable (fun τ => 1 / powerLawScale p τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  intro hI
  have hI' : IntegrableOn (fun τ : ℝ => τ ^ (-p)) (Ioo 0 t) :=
    hI.congr_fun (fun τ hτ => inv_scale_eq hτ.1.le) measurableSet_Ioo
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp hI'
  linarith

end Coelestis.Astrophysics
