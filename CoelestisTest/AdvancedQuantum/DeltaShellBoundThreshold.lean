import Coelestis.AdvancedQuantum.DeltaShellBoundThreshold

/-! Known-answer checks for `DeltaShellBoundThreshold`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : ∃! κ : ℝ, 0 < κ ∧ deltaShellJump 1 2 κ = 0 := by
  rw [delta_shell_positive_rate_exists_unique]
  all_goals norm_num

end Coelestis.AdvancedQuantum

open Coelestis.AdvancedQuantum

-- Shell radius a = 3: coupling g = 1/2 (g a = 3/2 > 1) binds, g = 1/4 (g a = 3/4 < 1) does not.
example : ∃! κ : ℝ, 0 < κ ∧ deltaShellJump 3 (1 / 2) κ = 0 := by
  rw [delta_shell_positive_rate_exists_unique]
  all_goals norm_num

example : ¬ ∃! κ : ℝ, 0 < κ ∧ deltaShellJump 3 (1 / 4) κ = 0 := by
  rw [delta_shell_positive_rate_exists_unique]
  all_goals norm_num
