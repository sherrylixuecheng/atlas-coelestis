import Coelestis.DefectsDiffusion.FisherFrozenLeakage

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

example : fisherFrozenBulk 1 1 2 0 = 2 := by
  simp [fisherFrozenBulk, erf]

example : ∃ D t : ℝ, 0 < D ∧ 0 < t ∧
    -D * deriv (fisherFrozenBulk D t 1) 0 = 1 / Real.sqrt Real.pi := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  rw [fisher_frozen_wall_flux (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)]
  simp

end Coelestis.DefectsDiffusion
