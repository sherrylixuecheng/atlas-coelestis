import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# RT-12 · Wigner correction for the Bell parabolic-barrier factor

For an ideal one-dimensional inverted parabolic barrier, take the Bell correction
to the classical TST rate as a model input. It is the multiplier `x / sin x`, where
`x = β ℏ ωBarrier / 2`, `β` is the inverse thermal energy and `ωBarrier` is the positive magnitude
of the unstable angular frequency. The physical branch above the crossover temperature
is `0 < x < π`. The Wigner approximation is `1 + x² / 6 = 1 + (β ℏ ωBarrier)² / 24`.

On the physical branch the Bell multiplier exceeds one. For `0 < x ≤ 1`, lower and upper
bounds from the sine series show that the Bell multiplier exceeds the Wigner polynomial by
at most `x⁴ / 30`, establishing the quadratic coefficient with a controlled quartic remainder.
The scattering law, its thermal integral, finite barrier truncation and anharmonic contributions
are outside this model.
-/

namespace Coelestis.RateTheory

/-- Bell's inverted-parabola TST multiplier on the physical branch `0 < x < π`. -/
noncomputable def bellParabolicFactor (x : ℝ) : ℝ := x / Real.sin x

/-- Wigner's leading parabolic-barrier correction, with `x = β ℏ ωBarrier / 2`. -/
noncomputable def wignerParabolicFactor (x : ℝ) : ℝ := 1 + x ^ 2 / 6

/-- The Bell multiplier enhances the classical rate throughout its physical branch. -/
theorem one_lt_bellParabolicFactor (x : ℝ) (hx : 0 < x) (hCrossover : x < Real.pi) :
    1 < bellParabolicFactor x := by
  rw [bellParabolicFactor, lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hx hCrossover), one_mul]
  exact Real.sin_lt hx

/-- The difference between Bell's factor and the Wigner approximation is bounded by a
quartic remainder on a high-temperature interval. -/
theorem bellParabolicFactor_sub_wigner_bounds (x : ℝ) (hx : 0 < x) (hxUpper : x ≤ 1) :
    0 < bellParabolicFactor x - wignerParabolicFactor x ∧
      bellParabolicFactor x - wignerParabolicFactor x ≤ x ^ 4 / 30 := by
  have hxSq : x ^ 2 ≤ 1 := by nlinarith
  have hSinLower := Real.sin_ge_sub_cube hx.le
  have hSinUpper : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
    have hTaylor := Real.abs_sin_sub_sum_range_le
      (r := x) (by rwa [abs_of_pos hx]) 2
    norm_num [Finset.sum_range_succ, abs_of_pos hx] at hTaylor
    linarith [(abs_le.mp hTaylor).2]
  have hSinScale : 5 * x / 6 ≤ Real.sin x := by
    nlinarith [mul_le_mul_of_nonneg_left hxSq hx.le]
  have hSinPos : 0 < Real.sin x := by linarith
  have hWignerPos : 0 ≤ wignerParabolicFactor x := by
    unfold wignerParabolicFactor
    positivity
  have hWignerUpper : wignerParabolicFactor x ≤ 7 / 6 := by
    unfold wignerParabolicFactor
    linarith
  have hNumerator : bellParabolicFactor x - wignerParabolicFactor x =
      (x - wignerParabolicFactor x * Real.sin x) / Real.sin x := by
    unfold bellParabolicFactor
    field_simp
  rw [hNumerator]
  constructor
  · apply div_pos _ hSinPos
    have hScaledUpper := mul_le_mul_of_nonneg_left hSinUpper hWignerPos
    have hScaledWigner := mul_le_mul_of_nonneg_right hWignerUpper
      (show 0 ≤ x ^ 5 / 120 by positivity)
    unfold wignerParabolicFactor at hScaledUpper hScaledWigner ⊢
    nlinarith [show 0 < x ^ 5 by positivity]
  · apply (div_le_iff₀ hSinPos).2
    have hScaledLower := mul_le_mul_of_nonneg_left hSinLower hWignerPos
    have hQuarticScale := mul_le_mul_of_nonneg_left hSinScale
      (show 0 ≤ x ^ 4 / 30 by positivity)
    unfold wignerParabolicFactor at hScaledLower ⊢
    nlinarith

end Coelestis.RateTheory
