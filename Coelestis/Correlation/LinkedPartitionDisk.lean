import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CR-18 · A zero-free disk for the commuting finite partition ratio

For diagonal commuting energy and perturbation operators the normalized
partition ratio is a positive weighted sum of exponential perturbations.
A uniform bound L on their scaled magnitudes controls the deviation
from one by 2 |z| L in a neighborhood of the reference point. The
partition ratio is therefore nonzero on |z| L < 1/2, a quantitative
domain available for a local logarithm. This does not cover
noncommuting operators or the thermodynamic limit.
-/
namespace Coelestis.Correlation

open Complex Finset

/-- The finite normalized diagonal partition ratio is nonzero in the stated disk. -/
theorem linked_partition_zero_free {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1) {z : ℂ} {L : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ L) (hDisk : ‖z‖ * L < 1 / 2) :
    (∑ i, (p i : ℂ) * exp (z * v i)) ≠ 0 := by
  have hMass : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hNorm
  have hDiff :
      (∑ i, (p i : ℂ) * exp (z * v i)) - 1 =
        ∑ i, (p i : ℂ) * (exp (z * v i) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hMass]
  have hBound : ‖(∑ i, (p i : ℂ) * exp (z * v i)) - 1‖ ≤ 2 * (‖z‖ * L) := by
    rw [hDiff]
    calc
      _ ≤ ∑ i, ‖(p i : ℂ) * (exp (z * v i) - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, p i * (2 * (‖z‖ * L)) := by
        apply sum_le_sum
        intro i hi
        have hzi : ‖z * v i‖ ≤ ‖z‖ * L := by
          rw [Complex.norm_mul]
          exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg z)
        have hz1 : ‖z * v i‖ ≤ 1 := by linarith
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left
          ((norm_exp_sub_one_le hz1).trans (by linarith)) (hp i)
      _ = _ := by rw [← sum_mul, hNorm, one_mul]
  intro h0
  rw [h0] at hBound
  have hOne : ‖(1 : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
  simp only [zero_sub, norm_neg, hOne] at hBound
  linarith

end Coelestis.Correlation
