import BoltzmannGaussian.CriticalScaling
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical-radius selection

The Track X lower bound uses the intermediate value theorem to choose a radius
whose transport displacement equals a fixed torus offset.
-/

open Filter Topology Set

namespace BoltzmannGaussian

/-- A continuous function starting at zero and tending to positive infinity
attains every positive target at a positive radius. -/
theorem existsPositiveRadiusOfContinuousTendstoAtTop
    {g : ℝ → ℝ} {target : ℝ}
    (htarget : 0 < target) (hg : Continuous g)
    (hg0 : g 0 = 0) (hgtop : Tendsto g atTop atTop) :
    ∃ r : ℝ, 0 < r ∧ g r = target := by
  have hlarge : ∀ᶠ r : ℝ in atTop, target < g r :=
    hgtop.eventually (eventually_gt_atTop target)
  have hpositive : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  obtain ⟨R, hRlarge, hRpositive⟩ := (hlarge.and hpositive).exists
  have htargetMem : target ∈ Icc (g 0) (g R) := by
    constructor
    · simpa [hg0] using htarget.le
    · exact hRlarge.le
  obtain ⟨r, hrIcc, hrequal⟩ :=
    intermediate_value_Icc hRpositive.le hg.continuousOn htargetMem
  refine ⟨r, ?_, hrequal⟩
  have hrnonneg : 0 ≤ r := hrIcc.1
  exact lt_of_le_of_ne hrnonneg fun hrzero => by
    subst r
    linarith [hrequal, hg0]

/-- Abstract critical-radius equation used in Track X. -/
theorem existsCriticalRadius
    {ν : ℝ → ℝ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hcontinuous : Continuous (fun r => r / ν r))
    (hzero : 0 / ν 0 = 0)
    (htop : Tendsto (fun r => r / ν r) atTop atTop) :
    ∃ r : ℝ, 0 < r ∧ ε * r / ν r = δ := by
  obtain ⟨r, hr, hratio⟩ := existsPositiveRadiusOfContinuousTendstoAtTop
    (div_pos hδ hε) hcontinuous hzero htop
  refine ⟨r, hr, ?_⟩
  calc
    ε * r / ν r = ε * (r / ν r) := by ring
    _ = ε * (δ / ε) := by rw [hratio]
    _ = δ := by field_simp [ne_of_gt hε]

end BoltzmannGaussian
