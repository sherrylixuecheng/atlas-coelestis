import Coelestis.GeneralRelativity.SchwarzschildBinet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open Real

noncomputable section

namespace Coelestis.GeneralRelativity

/-! Test data: the straight null line `x = 1` in the Schwarzschild chart with `M = 0` (flat
space, `κ = 0`, `E = L = 1`), parametrised by `τ` as `t = τ`, `r = √(1 + τ²)`, `θ = π/2`,
`φ = arctan τ`, with orbit `u = cos φ`. -/

private def lineQ (τ : ℝ) : Fin 4 → ℝ := ![τ, Real.sqrt (1 + τ * τ), π / 2, Real.arctan τ]

private def lineV (τ : ℝ) : Fin 4 → ℝ := ![1, τ / Real.sqrt (1 + τ * τ), 0, 1 / (1 + τ ^ 2)]

private lemma lineQ_one (τ : ℝ) : lineQ τ 1 = Real.sqrt (1 + τ * τ) := by simp [lineQ]
private lemma lineQ_two (τ : ℝ) : lineQ τ 2 = π / 2 := by simp [lineQ]
private lemma lineQ_three (τ : ℝ) : lineQ τ 3 = Real.arctan τ := by simp [lineQ]
private lemma lineV_zero (τ : ℝ) : lineV τ 0 = 1 := by simp [lineV]
private lemma lineV_one (τ : ℝ) : lineV τ 1 = τ / Real.sqrt (1 + τ * τ) := by simp [lineV]
private lemma lineV_two (τ : ℝ) : lineV τ 2 = 0 := by simp [lineV]
private lemma lineV_three (τ : ℝ) : lineV τ 3 = 1 / (1 + τ ^ 2) := by simp [lineV]

private lemma line_pos (τ : ℝ) : (0 : ℝ) < 1 + τ * τ := by nlinarith [mul_self_nonneg τ]

private lemma line_sq (τ : ℝ) : Real.sqrt (1 + τ * τ) ^ 2 = 1 + τ * τ :=
  Real.sq_sqrt (line_pos τ).le

private lemma line_inv (τ : ℝ) : (1 + τ ^ 2) * (1 + τ ^ 2)⁻¹ = 1 :=
  mul_inv_cancel₀ (by positivity)

private lemma line_radius_deriv (τ : ℝ) :
    HasDerivAt (fun t => Real.sqrt (1 + t * t)) (τ / Real.sqrt (1 + τ * τ)) τ := by
  have hf : HasDerivAt (fun t : ℝ => 1 + t * t) (1 * τ + τ * 1) τ :=
    ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).const_add 1
  have hs : Real.sqrt (1 + τ * τ) ≠ 0 := (Real.sqrt_pos.mpr (line_pos τ)).ne'
  refine (hf.sqrt (line_pos τ).ne').congr_deriv ?_
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs) hs]
  ring

private lemma line_velocity (τ : ℝ) : HasDerivAt lineQ (lineV τ) τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [lineQ, lineV] using hasDerivAt_id' τ
  · simpa [lineQ, lineV] using line_radius_deriv τ
  · simpa [lineQ, lineV] using hasDerivAt_const τ (π / 2)
  · simpa [lineQ, lineV] using Real.hasDerivAt_arctan τ

/-- The Schwarzschild quadratic form `g(w, w)` written out (diagonal metric). -/
private lemma sch_quadratic (M : ℝ) (y w : Fin 4 → ℝ) :
    ∑ i, ∑ j, Lightlike.schMetric M y i j * w i * w j =
      -(1 - 2 * M / y 1) * w 0 ^ 2 + (1 - 2 * M / y 1)⁻¹ * w 1 ^ 2 + y 1 ^ 2 * w 2 ^ 2 +
        y 1 ^ 2 * Real.sin (y 2) ^ 2 * w 3 ^ 2 := by
  simp [Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply, Fin.sum_univ_four] <;> ring

private lemma line_norm (τ : ℝ) :
    ∑ i, ∑ j, Lightlike.schMetric 0 (lineQ τ) i j * lineV τ i * lineV τ j = 0 := by
  have e1 : (1 : ℝ) - 2 * 0 / Real.sqrt (1 + τ * τ) = 1 := by simp
  rw [sch_quadratic, lineQ_one, lineQ_two, lineV_zero, lineV_one, lineV_two, lineV_three,
    Real.sin_pi_div_two, e1, inv_one, div_pow τ, line_sq]
  linear_combination (1 + (1 + τ ^ 2)⁻¹) * line_inv τ

private lemma line_energy (τ : ℝ) : schwarzschildEnergy 0 (lineQ τ) (lineV τ) = 1 := by
  unfold schwarzschildEnergy
  rw [lineV_zero]
  ring

private lemma line_angular (τ : ℝ) : schwarzschildAngularMomentum (lineQ τ) (lineV τ) = 1 := by
  unfold schwarzschildAngularMomentum
  rw [lineQ_one, lineQ_two, lineV_three, Real.sin_pi_div_two, line_sq]
  linear_combination line_inv τ

private lemma line_orbit (τ : ℝ) : Real.cos (lineQ τ 3) = (lineQ τ 1)⁻¹ := by
  rw [lineQ_three, lineQ_one, Real.cos_arctan, one_div, sq]

private lemma line_horizon (τ : ℝ) : 1 - 2 * 0 / lineQ τ 1 ≠ 0 := by simp

private lemma line_not_turning : lineV 1 1 ≠ 0 := by
  rw [lineV_one]
  exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (line_pos 1)).ne'

/-- Non-vacuity witness: every hypothesis of `schwarzschild_binet_of_radial_equation` holds
together for the straight null line in the `M = 0` chart, at a non-turning point `τ = 1`; the
conclusion is `u'' + u = 0` for `u = cos`. -/
example : -Real.cos (lineQ 1 3) + Real.cos (lineQ 1 3) =
    0 * 0 / 1 ^ 2 + 3 * 0 * Real.cos (lineQ 1 3) ^ 2 :=
  schwarzschild_binet_of_radial_equation 0 0 1 1 one_ne_zero lineQ lineV Real.cos
    (fun x => -Real.sin x) (fun x => -Real.cos x)
    (fun τ => by rw [lineQ_one]; exact Real.sqrt_pos.mpr (line_pos τ)) line_horizon
    line_velocity lineQ_two (fun τ => (line_norm τ).trans neg_zero.symm) line_energy
    line_angular Real.hasDerivAt_cos (fun x => (Real.hasDerivAt_sin x).fun_neg) line_orbit 1
    line_not_turning

/-- Known answer: `M = 1`, `L = 4`, `r = 4` satisfies `L²(r − 3M) = Mr²` (`16 = 16`), so
`r = 4` is a circular timelike radius and `u = 1/4` balances `M/L² + 3Mu² = 1/16 + 3/16`. -/
example : deriv (schwarzschildVeff 1 1 4) 4 = 0 :=
  (timelike_circular_iff_binet_constant (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Known answer: the photon sphere `r = 3M` with `M = 1`: `u = 1/3 = 3 · 1 · (1/3)²`. -/
example : deriv (schwarzschildVeff 1 0 1) 3 = 0 :=
  (null_circular_iff_binet_constant (by norm_num) (by norm_num)).mpr (by norm_num)

end Coelestis.GeneralRelativity
