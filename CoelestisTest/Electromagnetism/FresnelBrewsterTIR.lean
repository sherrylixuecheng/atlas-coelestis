import Coelestis.Electromagnetism.FresnelBrewsterTIR

/-!
# Tests for the EL-04 supplement · Brewster angle and total internal reflection

1. **The hypotheses can hold together** (Brewster): `n₁ = 1`, `n₂ = √3`, `θᵢ = π/3`,
   `θₜ = π/6` satisfy Snell's law (`sin(π/3) = √3 sin(π/6)`), `cos θₜ > 0`, `n₁ ≠ n₂`.
2. **Known answer**: there `tan θᵢ = √3 = n₂/n₁`, so `r_p = 0` (and `θᵢ + θₜ = π/2`).
3. **The hypotheses can hold together** (total internal reflection): `n₁ = 2`, `n₂ = 1`,
   `θᵢ = π/4`, `cos θᵢ > 0`, `n₂ = 1 < 2 sin(π/4) = √2`.
4. **Known answers**: there the evanescent cosine is `tirCosine = i` (`σ = √2`, `σ² − 1 = 1`),
   `|r_s| = 1`; at normal incidence with a real cosine `1`, `r_s = (n₁ − n₂)/(n₁ + n₂)`.
-/

namespace Coelestis.Electromagnetism.BrewsterTest

open Coelestis.Electromagnetism Complex

private lemma sqrt3_pos : (0 : ℝ) < √3 := by positivity

private lemma snell_brewster : 1 * Real.sin (Real.pi / 3) = √3 * Real.sin (Real.pi / 6) := by
  rw [Real.sin_pi_div_three, Real.sin_pi_div_six]; ring

/-- Non-vacuity and known answer: `r_p = 0` at `θᵢ = π/3` from `n₁ = 1` into `n₂ = √3`. -/
example : fresnelRp 1 (√3) (Real.pi / 3) (Real.pi / 6) = 0 := by
  have hne : (1 : ℝ) ≠ √3 := by
    intro h
    have := congrArg (· ^ 2) h
    simp only [one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
    norm_num at this
  refine (brewster_iff one_pos sqrt3_pos hne (by positivity) (by linarith [Real.pi_pos])
    snell_brewster (by rw [Real.cos_pi_div_six]; positivity)).2 ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring

/-- The same zero computed directly from the definition. -/
example : fresnelRp 1 (√3) (Real.pi / 3) (Real.pi / 6) = 0 := by
  rw [fresnelRp, Real.cos_pi_div_three, Real.cos_pi_div_six]; ring

private lemma sigma_tir : 2 * Real.sin (Real.pi / 4) / 1 = √2 := by
  rw [Real.sin_pi_div_four]; ring

/-- Known answer: at `θᵢ = π/4` from `n₁ = 2` into `n₂ = 1` the evanescent cosine is `i`. -/
private theorem tirCosine_value : tirCosine 2 1 (Real.pi / 4) = I := by
  rw [tirCosine, sigma_tir, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma hTIR : (1 : ℝ) < 2 * Real.sin (Real.pi / 4) := by
  rw [Real.sin_pi_div_four]
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Non-vacuity of `total_internal_reflection` and `tirCosine_spec`. -/
example : 0 < (tirCosine 2 1 (Real.pi / 4)).im :=
  (tirCosine_spec one_pos hTIR).2

example (r t : ℂ) :
    (SPolarizedC 2 1 (Real.pi / 4) (2 * Real.sin (Real.pi / 4) / 1) (tirCosine 2 1 (Real.pi / 4))
        r t → ‖r‖ = 1) ∧
      (PPolarizedC 2 1 (Real.pi / 4) (2 * Real.sin (Real.pi / 4) / 1)
        (tirCosine 2 1 (Real.pi / 4)) r t → ‖r‖ = 1) :=
  total_internal_reflection two_pos one_pos
    (by rw [Real.cos_pi_div_four]; positivity) hTIR r t

/-- Known answer: `|r_s| = |(√2 − i)/(√2 + i)| = 1`. -/
example : ‖fresnelRsC 2 1 (Real.pi / 4) I‖ = 1 := by
  simpa using (tir_norm_eq_one two_pos one_pos
    (by rw [Real.cos_pi_div_four]; positivity) 1).1

/-- Known answer: normal incidence with a real cosine `1`, `r_s = (n₁ − n₂)/(n₁ + n₂)`. -/
example : fresnelRsC 3 1 0 1 = 1 / 2 := by
  rw [fresnelRsC, Real.cos_zero]; norm_num

end Coelestis.Electromagnetism.BrewsterTest
