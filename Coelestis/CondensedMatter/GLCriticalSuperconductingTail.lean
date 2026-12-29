import Coelestis.CondensedMatter.GLCriticalInterfaceTranslation

/-!
# CD-20 · Superconducting-side tails of the positive critical planar interface

The critical first integral expresses the squared magnetic potential
in terms of the positive order parameter. Integrating its derivative
between that parameter and one bounds the first integral by two
quadratic expressions in the order-parameter defect. The bounds give
the limiting ratio of magnetic potential to defect, and the first-order
equation gives the logarithmic growth rate of the defect.

The result uses the positive critical Bogomolny profile and its
superconducting endpoint normalization. It does not fix a translated
tail amplitude or treat noncritical and multidimensional profiles.
Catalogue id: CD-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Quadratic bounds for the superconducting endpoint potential. -/
theorem gl_critical_superconducting_potential_bounds (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    2 * (1 - u) ^ 2 ≤ u ^ 2 - 1 - 2 * Real.log u ∧
      u ^ 2 - 1 - 2 * Real.log u ≤ ((1 + u) / u) * (1 - u) ^ 2 := by
  let F (v : ℝ) := 1 + 2 * Real.log v - v ^ 2
  let H (v : ℝ) := 2 * (1 - v) * ((1 + v) / v)
  have hFd (v : ℝ) (hv : 0 < v) : HasDerivAt F (H v) v := by
    apply ((((Real.hasDerivAt_log hv.ne').const_mul 2).const_add 1).sub
      ((hasDerivAt_id' v).fun_pow 2)).congr_deriv
    dsimp only [H]
    norm_num <;> field_simp [hv.ne'] <;> ring
  have hHCont : ContinuousOn H (Icc u 1) := by
    have hFrac : ContinuousOn (fun v : ℝ => (1 + v) / v) (Icc u 1) :=
      (continuous_const.add continuous_id).continuousOn.div continuous_id.continuousOn
        (fun v hv => (hu₀.trans_le hv.1).ne')
    exact (by fun_prop : Continuous (fun v : ℝ => 2 * (1 - v))).continuousOn.mul hFrac
  have hHint : IntervalIntegrable H volume u 1 := hHCont.intervalIntegrable_of_Icc hu₁.le
  have hPotential : (∫ v in u..1, H v) = u ^ 2 - 1 - 2 * Real.log u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => by
      rw [uIcc_of_le hu₁.le] at hv
      exact hFd v (hu₀.trans_le hv.1)) hHint]
    norm_num [F] <;> ring
  let B := (1 + u) / u
  have hLowCont : Continuous (fun v : ℝ => 4 * (1 - v)) := by fun_prop
  have hHighCont : Continuous (fun v : ℝ => 2 * (1 - v) * B) := by fun_prop
  have hLowIntegral : (∫ v in u..1, 4 * (1 - v)) = 2 * (1 - u) ^ 2 := by
    have hDeriv (v : ℝ) : HasDerivAt (fun t => -2 * (1 - t) ^ 2) (4 * (1 - v)) v := by
      apply ((((hasDerivAt_id' v).const_sub 1).fun_pow 2).const_mul (-2)).congr_deriv
      norm_num <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hDeriv v)
      (hLowCont.intervalIntegrable _ _)]
    norm_num <;> ring
  have hHighIntegral : (∫ v in u..1, 2 * (1 - v) * B) = B * (1 - u) ^ 2 := by
    have hDeriv (v : ℝ) : HasDerivAt (fun t => -B * (1 - t) ^ 2) (2 * (1 - v) * B) v := by
      apply ((((hasDerivAt_id' v).const_sub 1).fun_pow 2).const_mul (-B)).congr_deriv
      norm_num <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hDeriv v)
      (hHighCont.intervalIntegrable _ _)]
    norm_num <;> ring
  change 2 * (1 - u) ^ 2 ≤ _ ∧ _ ≤ B * (1 - u) ^ 2
  rw [← hLowIntegral, ← hHighIntegral, ← hPotential]
  constructor
  · apply intervalIntegral.integral_mono_on hu₁.le (hLowCont.intervalIntegrable _ _) hHint
    intro v hv
    have hvPos := hu₀.trans_le hv.1
    have hFrac : 2 ≤ (1 + v) / v := (le_div_iff₀ hvPos).2 (by linarith only [hv.2])
    calc
      4 * (1 - v) = 2 * (1 - v) * 2 := by ring
      _ ≤ H v := mul_le_mul_of_nonneg_left hFrac
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.2))
  · apply intervalIntegral.integral_mono_on hu₁.le hHint (hHighCont.intervalIntegrable _ _)
    intro v hv
    have hvPos := hu₀.trans_le hv.1
    have hFrac : (1 + v) / v ≤ B := by
      dsimp only [B]
      exact (div_le_div_iff₀ hvPos hu₀).2 (by linarith only [hv.1])
    exact mul_le_mul_of_nonneg_left hFrac (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.2))

/-- The magnetic-potential to amplitude-defect ratio tends to √2,
and the logarithmic defect growth rate tends to one. -/
theorem gl_critical_superconducting_tail_limits (f A : ℝ → ℝ)
    (h : glPositiveCriticalProfile f A) :
    (∀ x, Real.sqrt 2 ≤ A x / (1 - f x) ∧
      A x / (1 - f x) ≤ Real.sqrt ((1 + f x) / f x)) ∧
    Tendsto (fun x => A x / (1 - f x)) atBot (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun x => deriv (fun t => Real.log (1 - f t)) x) atBot (𝓝 1) := by
  obtain ⟨hRange, hF, hA, hFL, hAL⟩ := h
  have hRatio (x : ℝ) : Real.sqrt 2 ≤ A x / (1 - f x) ∧
      A x / (1 - f x) ≤ Real.sqrt ((1 + f x) / f x) := by
    obtain ⟨hPositive, hBelow, hMagnetic⟩ := hRange x
    have hFirst := gl_planar_first_integral_at_superconducting_endpoint f A
      (fun t => (hRange t).1) hF hA hFL hAL x
    have hSquare : f x ^ 2 - 1 - 2 * Real.log (f x) = A x ^ 2 := by linarith only [hFirst]
    obtain ⟨hLow, hHigh⟩ := gl_critical_superconducting_potential_bounds (f x) hPositive hBelow
    rw [hSquare] at hLow hHigh
    have hGap : 0 < 1 - f x := sub_pos.mpr hBelow
    have hRatio₀ := div_nonneg hMagnetic.le hGap.le
    constructor
    · apply (sq_le_sq₀ (Real.sqrt_nonneg 2) hRatio₀).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow, le_div_iff₀ (sq_pos_of_pos hGap)]
      exact hLow
    · apply (sq_le_sq₀ hRatio₀ (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity), div_pow, div_le_iff₀ (sq_pos_of_pos hGap)]
      exact hHigh
  have hCoeff : Tendsto (fun x => (1 + f x) / f x) atBot (𝓝 2) := by
    have hQuot := (hFL.const_add 1).div hFL one_ne_zero
    change Tendsto (fun x => (1 + f x) / f x) atBot (𝓝 (((1 : ℝ) + 1) / 1)) at hQuot
    simpa only [div_one, one_add_one_eq_two] using hQuot
  have hUpper : Tendsto (fun x => Real.sqrt ((1 + f x) / f x)) atBot (𝓝 (Real.sqrt 2)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hCoeff
  have hRatioLimit : Tendsto (fun x => A x / (1 - f x)) atBot (𝓝 (Real.sqrt 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun x => (hRatio x).1) (fun x => (hRatio x).2)
  refine ⟨hRatio, hRatioLimit, ?_⟩
  have hRate (x : ℝ) : deriv (fun t => Real.log (1 - f t)) x =
      (A x / (1 - f x)) * f x / Real.sqrt 2 := by
    rw [(((hF x).const_sub 1).log (sub_pos.mpr (hRange x).2.1).ne').deriv]
    ring
  simp_rw [hRate]
  have hSqrt : Real.sqrt 2 ≠ 0 := by positivity
  simpa only [mul_one, div_self hSqrt] using (hRatioLimit.mul hFL).div_const (Real.sqrt 2)

end Coelestis.CondensedMatter
