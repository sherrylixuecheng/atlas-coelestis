import Coelestis.Elasticity.HallPetch

/-!
# Tests for EA-13 · Hall–Petch relation from dislocation pile-ups

1. **The hypotheses can hold together**: `κ = μ = b = d = 1`, `τ* = 4`, `τ₀ = 0`: at `τa = 2` the
   pile-up holds `n = 2` dislocations, the tip stress is `4 = τ*` and slip is transmitted.
2. **Known answer**: the same data give `k = √4 = 2` and `τ_y = τ₀ + 2`; at `d = 4`, `τ_y = τ₀ + 1`.
3. **Known answer** (Englib `yieldStress_quarter`): a quarter of the grain size doubles the
   Hall–Petch excess `τ_y − τ₀`.
4. Below the threshold (`τa = 1`) the tip stress is `1 < τ*`: no transmission.
-/

namespace Coelestis.Elasticity.HallPetchTest

open Coelestis.Elasticity

private theorem pileUpCount_unit : pileUpCount 1 1 1 2 1 = 2 := by norm_num [pileUpCount]

private theorem transmits_witness : SlipTransmits 1 1 1 0 4 1 2 := by
  refine ⟨by norm_num, ?_⟩
  norm_num [pileUpTipStress, pileUpCount]

private theorem hallPetchCoefficient_unit : hallPetchCoefficient 1 1 1 4 = 2 := by
  rw [hallPetchCoefficient, show (4 : ℝ) * 1 * 1 / 1 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private theorem hallPetchYield_unit (τ₀ : ℝ) : hallPetchYield 1 1 1 τ₀ 4 1 = τ₀ + 2 := by
  rw [hallPetchYield, Englib.GrainSize.yieldStress, hallPetchCoefficient_unit, Real.sqrt_one,
    div_one]

private theorem hallPetchYield_four (τ₀ : ℝ) : hallPetchYield 1 1 1 τ₀ 4 4 = τ₀ + 1 := by
  have h : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hallPetchYield, Englib.GrainSize.yieldStress, hallPetchCoefficient_unit, h]
  norm_num

/-- The witness agrees with the main theorem: transmission at `τa = 2 = τ_y`. -/
private theorem transmits_at_yield : SlipTransmits 1 1 1 0 4 1 (hallPetchYield 1 1 1 0 4 1) :=
  (slipTransmits_iff one_pos one_pos one_pos (by norm_num) one_pos).2 rfl

private theorem quarter_doubles {κ μ b τ₀ τstar d : ℝ} (hd : 0 ≤ d) :
    hallPetchYield κ μ b τ₀ τstar (d / 4) - τ₀ = 2 * (hallPetchYield κ μ b τ₀ τstar d - τ₀) :=
  Englib.GrainSize.yieldStress_quarter hd

private theorem below_threshold : pileUpTipStress 1 1 1 (1 - 0) 1 < 4 := by
  norm_num [pileUpTipStress, pileUpCount]

private theorem below_threshold_yield : (1 : ℝ) < hallPetchYield 1 1 1 0 4 1 :=
  (pileUpTipStress_lt_iff one_pos one_pos one_pos (by norm_num) one_pos (by norm_num)).1
    below_threshold

end Coelestis.Elasticity.HallPetchTest
