import Coelestis.GeneralRelativity.SchwarzschildOrbitEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-! Test data: the straight null line `x = 1` in flat space (`M = 0`, `κ = 0`, `L = E = 1`),
parametrised by `τ` as `r = √(1 + τ²)`, `φ = arctan τ`, with orbit `u = cos φ`. -/

private lemma line_radius_pos (τ : ℝ) : 0 < Real.sqrt (1 + τ * τ) :=
  Real.sqrt_pos.mpr (by nlinarith [mul_self_nonneg τ])

private lemma line_radius_deriv (τ : ℝ) :
    HasDerivAt (fun t => Real.sqrt (1 + t * t)) (τ / Real.sqrt (1 + τ * τ)) τ := by
  have hf : HasDerivAt (fun t : ℝ => 1 + t * t) (1 * τ + τ * 1) τ :=
    ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).const_add 1
  have hne : (1 : ℝ) + τ * τ ≠ 0 :=
    (by nlinarith [mul_self_nonneg τ] : (0 : ℝ) < 1 + τ * τ).ne'
  refine (hf.sqrt hne).congr_deriv ?_
  have hs : Real.sqrt (1 + τ * τ) ≠ 0 := (line_radius_pos τ).ne'
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs) hs]
  ring

private lemma line_orbit (τ : ℝ) : Real.cos (Real.arctan τ) = (Real.sqrt (1 + τ * τ))⁻¹ := by
  rw [Real.cos_arctan, sq, one_div]

private lemma line_angular (τ : ℝ) : Real.sqrt (1 + τ * τ) ^ 2 * (1 / (1 + τ ^ 2)) = 1 := by
  have h0 : (0 : ℝ) ≤ 1 + τ * τ := by nlinarith [mul_self_nonneg τ]
  rw [Real.sq_sqrt h0, ← sq]
  exact mul_one_div_cancel (by positivity)

private lemma line_energy (τ : ℝ) :
    (τ / Real.sqrt (1 + τ * τ)) ^ 2 =
      1 ^ 2 - (1 - 2 * 0 / Real.sqrt (1 + τ * τ)) * (0 + 1 ^ 2 / Real.sqrt (1 + τ * τ) ^ 2) := by
  have h0 : (0 : ℝ) ≤ 1 + τ * τ := by nlinarith [mul_self_nonneg τ]
  have hne : (1 : ℝ) + τ * τ ≠ 0 :=
    (by nlinarith [mul_self_nonneg τ] : (0 : ℝ) < 1 + τ * τ).ne'
  rw [div_pow, Real.sq_sqrt h0]
  linear_combination mul_inv_cancel₀ hne

private lemma line_not_turning : (1 : ℝ) / Real.sqrt (1 + 1 * 1) ≠ 0 := by positivity

/-- Non-vacuity witness: every hypothesis of `schwarzschild_orbit_equation` holds for the
straight null line, at a non-turning point, and the conclusion is `u'' + u = 0`. -/
example : -Real.cos (Real.arctan 1) + Real.cos (Real.arctan 1) =
    0 * 0 / 1 ^ 2 + 3 * 0 * Real.cos (Real.arctan 1) ^ 2 :=
  schwarzschild_orbit_equation 0 1 1 0 one_ne_zero
    (fun t => Real.sqrt (1 + t * t)) Real.arctan (fun t => t / Real.sqrt (1 + t * t))
    (fun t => 1 / (1 + t ^ 2)) Real.cos (fun x => -Real.sin x) (fun x => -Real.cos x)
    line_radius_pos line_radius_deriv Real.hasDerivAt_arctan Real.hasDerivAt_cos
    (fun x => (Real.hasDerivAt_sin x).fun_neg) line_orbit line_angular line_energy 1
    line_not_turning

/-- Known answer: the photon sphere `u = 1/(3M)` balances the null right-hand side
`u = 3 M u²`, so it is a constant solution of `u'' + u = 3 M u²`. -/
example (M : ℝ) (hM : M ≠ 0) : 1 / (3 * M) = 3 * M * (1 / (3 * M)) ^ 2 := by
  have h3M : 3 * M ≠ 0 := mul_ne_zero three_ne_zero hM
  linear_combination (-(1 / (3 * M))) * mul_one_div_cancel h3M

end Coelestis.GeneralRelativity
