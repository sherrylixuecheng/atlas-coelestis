import Coelestis.PhaseTransformations.ZeldovichAttachmentContinuity

/-!
# Tests for PT-06 · Attachment continuity

1. Known values of the attachment profile.
2. The normalized sum cannot also tend to `1`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations.Test

/-- Test 1: values at and off the critical size. -/
example : isolatedAttachment 1 = 1 ∧ isolatedAttachment (1 / 2) = 2 := by
  constructor
  · exact if_pos rfl
  · exact if_neg (by norm_num)

open Filter Topology Finset in
/-- Test 2: the conclusion of the weighted Laplace theorem fails for this profile. -/
example : ¬ Tendsto (fun k : ℕ => Real.sqrt (1 / (Real.pi * k)) *
    ∑ n ∈ Ico 1 (2 * k), Real.exp (-(1 * k * nucleationShape ((n : ℝ) / k))) /
      isolatedAttachment ((n : ℝ) / k)) atTop (𝓝 1) := by
  intro h
  have hEq := tendsto_nhds_unique h (tendsto_isolatedAttachment_sum (κ := 1) one_pos)
  norm_num at hEq

end Coelestis.PhaseTransformations.Test
