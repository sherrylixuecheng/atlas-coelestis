import Coelestis.GeneralRelativity.SchwarzschildOrbitEquation
import Stoodfast.Fields.Astrophysics.Relativity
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

-- ==== appended: R-GR03-GR32 (Claude Opus 5.5 medium, 2026-12-25) ====

section ApsidalAngle

open Real

/-! Test data for the apsidal angle: `M = 1`, `p = 13`, `e = 1/2`, so `(3 + e²) M = 13/4`,
`L² = M p² / (p − 13/4) = 52/3`, the turning values are `1/26` and `3/26`, and
`2M(3 + e) = 7 < 13`. -/

private lemma apsidal_test_L :
    (1 : ℝ) / √(52 / 3) ^ 2 = (13 - (3 + (1 / 2 : ℝ) ^ 2) * 1) / 13 ^ 2 := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Non-vacuity: the hypotheses hold together for a concrete orbit, which starts at the apoapsis
value `1/26` and reaches the periapsis value `3/26` after half the apsidal angle. -/
example : ∃ u : ℝ → ℝ, u 0 = 1 / 26 ∧
    u ((∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * 1 / 13 * (3 - 1 / 2 * Real.cos χ))) / 2) = 3 / 26 := by
  obtain ⟨u, du, hu, hdu, h0, hd0⟩ := schwarzschild_apsidal_orbit_exists 1 13 (1 / 2) √(52 / 3)
    one_pos (by norm_num) (by norm_num) (by norm_num) apsidal_test_L
  have h := (schwarzschild_apsidal_angle_integral 1 13 (1 / 2) √(52 / 3) one_pos (by norm_num)
    (by norm_num) (by norm_num) apsidal_test_L u du hu hdu h0 hd0).2.2.1
  exact ⟨u, by rw [h0]; norm_num, by rw [h]; norm_num⟩

/-- Known answer: with `M = 0` the integrand is `1` and the apsidal angle is the Newtonian `2π`
(closed ellipses, no advance). -/
example (p e : ℝ) :
    ∫ χ in (0:ℝ)..2 * π, 1 / √(1 - 2 * 0 / p * (3 - e * Real.cos χ)) = 2 * π := by
  simp

/-- The advance `Φ − 2π` is the stoodfast-lean periapsis integral `precessionS e ε` with
`ε = 2M/p` (definitional), so GR-03.1–GR-03.3 apply to it. -/
example (M p e : ℝ) :
    2 * (∫ χ in (0:ℝ)..π, 1 / √(1 - 2 * M / p * (3 - e * Real.cos χ))) - 2 * π =
      Stoodfast.Fields.Astrophysics.precessionS e (2 * M / p) := rfl

end ApsidalAngle

end Coelestis.GeneralRelativity
