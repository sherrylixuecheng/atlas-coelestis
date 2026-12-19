import Coelestis.AdvancedQuantum.DeltaShellBoundThreshold

/-! Known-answer checks for `DeltaShellBoundThreshold`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : ∃! κ : ℝ, 0 < κ ∧ deltaShellJump 1 2 κ = 0 := by
  rw [delta_shell_positive_rate_exists_unique]
  all_goals norm_num

end Coelestis.AdvancedQuantum
