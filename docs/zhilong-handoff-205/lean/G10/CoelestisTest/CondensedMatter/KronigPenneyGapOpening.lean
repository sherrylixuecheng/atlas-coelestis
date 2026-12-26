import Coelestis.CondensedMatter.KronigPenneyGapOpening

/-!
# Tests for Kronig-Penney gap opening (CD-03)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

/-- Known answer: equal wave numbers give the free-particle discriminant. -/
example (q b w : ℝ) (hq : q ≠ 0) :
    kpDiscriminant q q b w = Real.cos (q * b + q * w) := by
  rw [kpDiscriminant, div_self hq, Real.cos_add]
  ring

/-- Known answer at both phases `π/2`: the discriminant is minus the mean ratio `5/4`. -/
example : kpDiscriminant (2 * Real.pi) Real.pi (1 / 4) (1 / 2) = -(5 / 4) := by
  have hPi := Real.pi_ne_zero
  rw [kpDiscriminant, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp
  norm_num

/-- Non-vacuity: the same data satisfy the hypotheses of the gap theorem with `n = 1`. -/
example : 1 < |kpDiscriminant (2 * Real.pi) Real.pi (1 / 4) (1 / 2)| := by
  have hPi := Real.pi_pos
  refine kp_gap_open_at_resonance (by linarith) hPi (fun h => by linarith) 1
    (by push_cast; ring) ?_
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact one_ne_zero

end Coelestis.CondensedMatter.Test
