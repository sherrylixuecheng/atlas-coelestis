import Coelestis.RateTheory.WignerBell

/-!
# RT-12 · Wigner and Bell corrections

Use `x = 1` to instantiate both temperature-domain hypotheses and `x = π/2` to check
the Bell factor where the sine is exactly one.
-/

namespace Coelestis.RateTheory.Test

example : 1 < bellParabolicFactor 1 ∧
    0 < bellParabolicFactor 1 - wignerParabolicFactor 1 ∧
    bellParabolicFactor 1 - wignerParabolicFactor 1 ≤ 1 / 30 := by
  refine ⟨one_lt_bellParabolicFactor 1 one_pos (by linarith [Real.two_le_pi]), ?_⟩
  simpa using bellParabolicFactor_sub_wigner_bounds 1 one_pos le_rfl

example : wignerParabolicFactor 1 = 7 / 6 := by
  norm_num [wignerParabolicFactor]

example : bellParabolicFactor (Real.pi / 2) = Real.pi / 2 := by
  simp [bellParabolicFactor, Real.sin_pi_div_two]

end Coelestis.RateTheory.Test
