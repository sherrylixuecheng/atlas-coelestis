import Coelestis.SoftMatter.SquareSAWScaling

/-!
# Checks for the square-lattice ratio criterion (PS-04)

A geometric sequence satisfies every hypothesis of the general criterion and
has zero corrected log ratios at exponent zero. The actual first square-lattice
ratio, from counts 4 and 12, checks the index and the 11/32 correction.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology BigOperators

namespace Coelestis.SoftMatter

private theorem geometric_remainder_zero (k : ℕ) :
    logRatioRemainder (fun j => (2 : ℝ) ^ j) 2 0 k = 0 := by
  have hpow : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [logRatioRemainder, pow_succ, mul_comm ((2 : ℝ) ^ (k + 1)) 2,
    mul_div_cancel_right₀ _ hpow]
  simp

example :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun n : ℕ => (2 : ℝ) ^ n / ((2 : ℝ) ^ n * (n : ℝ) ^ (0 : ℝ))) atTop (𝓝 A) := by
  apply (positive_scaling_iff_log_ratio_partial_sums
    (a := fun n => (2 : ℝ) ^ n) (μ := 2) (α := 0) (by intro n; positivity)
    (by norm_num)).mpr
  exact ⟨0, by simpa only [geometric_remainder_zero, Finset.sum_const_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩

example (μ : ℝ) :
    logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32) 0 =
      Real.log 3 - Real.log μ - 11 / 32 := by
  change Real.log ((sawCount 2 : ℝ) / (sawCount 1 : ℝ)) - Real.log μ -
    (11 / 32) / ((0 : ℝ) + 1) = _
  norm_num [sawCount_one, sawCount_two]

end Coelestis.SoftMatter
