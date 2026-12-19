import Coelestis.Elasticity.PeierlsSamplingStress
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Width and period both one meet the decay regime. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

private theorem testRatio : pnSamplingRatio 1 1 ≤ 1 / 2 := by
  unfold pnSamplingRatio
  calc
    _ ≤ Real.exp (-1) := (Real.exp_le_exp).2 (by
      have h := Real.pi_gt_three
      norm_num
      linarith)
    _ ≤ _ := Real.exp_neg_one_lt_half.le

example : ∃ σ : ℝ,
    HasDerivAt (fun y => (1 * (1 - pnSamplingRatio 1 1 ^ 2)) /
      pnSamplingDenom (pnSamplingRatio 1 1) (2 * Real.pi / 1) y) σ 0 :=
  let ⟨σ, h, _⟩ := pn_sampled_stress_bound 1 1 1 0 (by norm_num) testRatio
  ⟨σ, h⟩

example : pnSamplingDenom (1 / 2) 3 0 = 1 / 4 := by
  norm_num [pnSamplingDenom]

end Coelestis.Elasticity
