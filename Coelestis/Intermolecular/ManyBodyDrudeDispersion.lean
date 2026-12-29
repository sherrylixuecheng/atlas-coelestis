import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.Ring

/-!
# IM-03 · Pairwise summation of Drude dispersion: mode bound and nonadditivity

For coupled identical Drude oscillators the zero-point shift, in units of `ħω₀/2`, is the sum of
`√(1 + x) - 1` over the eigenvalues `x` of the dimensionless coupling matrix `T`. The linear
terms cancel because `T` is traceless and the quadratic terms sum to `-tr T²/8`, which is a sum
over pairs. The cubic remainder is bounded here mode by mode, for every stable coupling
`x ≥ -1` and without a smallness condition.

`drude_trimer_not_pairwise` shows that the pair sum is not exact: three one-dimensional
oscillators with common coupling `1/2` have mode couplings `1, -1/2, -1/2`, and their shift
differs from the sum of the three pair shifts.
Not covered: the passage from the coupling matrix to its eigenvalues, retardation and higher
multipoles. Catalogue id: IM-03. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Intermolecular

/-- Zero-point shift of one mode in units of `ħω₀/2`. -/
noncomputable def drudeModeShift (x : ℝ) : ℝ := Real.sqrt (1 + x) - 1

/-- Exact cubic form of the remainder after the quadratic (pairwise) term. -/
theorem drudeModeShift_remainder {x : ℝ} (hx : -1 ≤ x) :
    drudeModeShift x - x / 2 + x ^ 2 / 8 =
      (Real.sqrt (1 + x) - 1) ^ 3 * (Real.sqrt (1 + x) + 3) / 8 := by
  have hSq := Real.sq_sqrt (show 0 ≤ 1 + x by linarith)
  unfold drudeModeShift
  generalize Real.sqrt (1 + x) = s at *
  rw [show x = s ^ 2 - 1 by linarith only [hSq]]
  ring

/-- The remainder is at most `(3/8)|x|³` for every stable coupling. -/
theorem abs_drudeModeShift_remainder_le {x : ℝ} (hx : -1 ≤ x) :
    |drudeModeShift x - x / 2 + x ^ 2 / 8| ≤ 3 / 8 * |x| ^ 3 := by
  let s := Real.sqrt (1 + x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hxFactored : x = (s - 1) * (s + 1) := by linarith only [hsq]
  have hWeight : (s + 3) / 8 ≤ 3 / 8 * (s + 1) ^ 3 := by
    nlinarith only [hs, sq_nonneg s, mul_nonneg hs (sq_nonneg s)]
  have hFactor := mul_le_mul_of_nonneg_left hWeight (pow_nonneg (abs_nonneg (s - 1)) 3)
  rw [drudeModeShift_remainder hx]
  change |(s - 1) ^ 3 * (s + 3) / 8| ≤ 3 / 8 * |x| ^ 3
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ s + 3),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), hxFactored, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ s + 1), mul_pow]
  convert hFactor using 1 <;> ring

/-- Three mutually coupled oscillators are not described by the sum of pair shifts. The modes
of the trimer at coupling `1/2` have couplings `1, -1/2, -1/2`; a pair has `1/2, -1/2`. -/
theorem drude_trimer_not_pairwise :
    drudeModeShift 1 + 2 * drudeModeShift (-(1 / 2)) ≠
      3 * (drudeModeShift (1 / 2) + drudeModeShift (-(1 / 2))) := by
  have hSmall := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hLarge := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hTwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hDouble : Real.sqrt 2 = 2 * Real.sqrt (1 / 2) := by
    have hSq : (Real.sqrt 2) ^ 2 = (2 * Real.sqrt (1 / 2)) ^ 2 := by
      rw [mul_pow, hSmall, hTwo]
      norm_num
    exact le_antisymm ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hSq.le)
      ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hSq.ge)
  have hLower : 7 / 10 < Real.sqrt (1 / 2) := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hSmall]
    norm_num
  have hUpper : Real.sqrt (3 / 2) < 37 / 30 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hLarge]
    norm_num
  unfold drudeModeShift
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hDouble]
  intro h
  linarith only [hLower, hUpper, h]

end Coelestis.Intermolecular
