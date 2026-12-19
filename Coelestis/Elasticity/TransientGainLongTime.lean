import FilamentFracture.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Long-time decay of the specified non-normal gain (EA-29)

For the given two-dimensional Jordan-block gain, positive damping eventually
dominates its transient amplification. At nonnegative time the square-root
factor is at most 1 + m t. The resulting linear-times-exponential envelope
tends to zero, proving long-time decay even above the amplification threshold.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- The specified transient gain is bounded by a linear-times-exponential envelope. -/
theorem nonnormal_gain_exponential_envelope (b m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    FilamentFracture.gain b m t ≤ Real.exp (-(b * t)) * (1 + m * t) := by
  have hmt : 0 ≤ m * t := mul_nonneg hm ht
  have hRoot : Real.sqrt (4 + (m * t) ^ 2) ≤ 2 + m * t := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- At positive damping the specified gain tends to zero even when it initially grows. -/
theorem nonnormal_gain_tendsto_zero {b m : ℝ} (hb : 0 < b) (hm : 0 ≤ m) :
    Tendsto (FilamentFracture.gain b m) atTop (𝓝 0) := by
  have hScale : Tendsto (fun t : ℝ => b * t) atTop atTop := tendsto_id.const_mul_atTop hb
  have hConst := Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
  have hLinear := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale
  have hEnvelope : Tendsto (fun t : ℝ => Real.exp (-(b * t)) * (1 + m * t)) atTop (𝓝 0) := by
    have h := hConst.add (hLinear.const_mul (m / b))
    simp only [zero_add, mul_zero] at h
    apply h.congr
    intro t
    dsimp
    field_simp
  refine squeeze_zero' ?_ ?_ hEnvelope
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hm ht)) (by norm_num))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact nonnormal_gain_exponential_envelope _ _ _ hm ht

end Coelestis.Elasticity
