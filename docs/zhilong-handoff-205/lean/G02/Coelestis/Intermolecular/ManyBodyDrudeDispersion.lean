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
multipoles. Catalogue id: IM-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Intermolecular

/-- Zero-point shift of one mode in units of `ħω₀/2`. -/
noncomputable def drudeModeShift (x : ℝ) : ℝ := Real.sqrt (1 + x) - 1

/-- Exact cubic form of the remainder after the quadratic (pairwise) term. -/
theorem drudeModeShift_remainder {x : ℝ} (hx : -1 ≤ x) :
    drudeModeShift x - x / 2 + x ^ 2 / 8 =
      (Real.sqrt (1 + x) - 1) ^ 3 * (Real.sqrt (1 + x) + 3) / 8 := by
  have hs : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hxs : x = Real.sqrt (1 + x) ^ 2 - 1 := by linarith
  unfold drudeModeShift
  generalize Real.sqrt (1 + x) = s at hxs ⊢
  rw [hxs]
  ring

/-- The remainder is at most `(3/8)|x|³` for every stable coupling. -/
theorem abs_drudeModeShift_remainder_le {x : ℝ} (hx : -1 ≤ x) :
    |drudeModeShift x - x / 2 + x ^ 2 / 8| ≤ 3 / 8 * |x| ^ 3 := by
  rw [drudeModeShift_remainder hx]
  have hs : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
  have hxs : x = (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) := by nlinarith [hs]
  generalize Real.sqrt (1 + x) = s at hs0 hxs ⊢
  rw [hxs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ s + 1 by linarith), abs_div, abs_mul, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ s + 3 by linarith),
    abs_of_pos (show (0 : ℝ) < 8 by norm_num), mul_pow]
  have hA : 0 ≤ |s - 1| ^ 3 := pow_nonneg (abs_nonneg _) 3
  have hPoly : s + 3 ≤ 3 * (s + 1) ^ 3 := by nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  nlinarith [mul_le_mul_of_nonneg_left hPoly hA]

/-- Three mutually coupled oscillators are not described by the sum of pair shifts. The modes
of the trimer at coupling `1/2` have couplings `1, -1/2, -1/2`; a pair has `1/2, -1/2`. -/
theorem drude_trimer_not_pairwise :
    drudeModeShift 1 + 2 * drudeModeShift (-(1 / 2)) ≠
      3 * (drudeModeShift (1 / 2) + drudeModeShift (-(1 / 2))) := by
  unfold drudeModeShift
  intro h
  have hs : Real.sqrt (1 + -(1 / 2)) ^ 2 = 1 / 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : 0 ≤ Real.sqrt (1 + -(1 / 2)) := Real.sqrt_nonneg _
  have hp : Real.sqrt (1 + 1) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hp0 : 0 ≤ Real.sqrt (1 + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (1 + 1 / 2) ^ 2 = 3 / 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  generalize Real.sqrt (1 + -(1 / 2)) = s at h hs hs0
  generalize Real.sqrt (1 + 1) = p at h hp hp0
  generalize Real.sqrt (1 + 1 / 2) = q at h hq
  have hps : p = 2 * s := by
    have hSq : p ^ 2 = (2 * s) ^ 2 := by rw [mul_pow, hs, hp]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with h' | h'
    · exact h'
    · linarith
  have hLinear : 3 * q = s + 3 := by linarith
  have hSquare : (3 * q) ^ 2 = (s + 3) ^ 2 := by rw [hLinear]
  have hsValue : s = 2 / 3 := by nlinarith
  rw [hsValue] at hs
  norm_num at hs

end Coelestis.Intermolecular
