import LandauDamping.Parameters.PublicBridge

/-!
# Completion parameters

The final public assembly uses a single strengthened integer moment floor.  This module records
that floor and the three elementary consequences consumed by the endpoint packets.  It contains
no analytic argument and does not alter `LDParameters`.
-/

namespace LandauDamping

namespace Limit

/-- The public moment floor approved for the completion packets. -/
def completionMomentOrder (d : ℕ) : ℕ := 3 * (d / 2) + 7

/-- The completion moment floor is positive in every dimension. -/
theorem completionMomentOrder_pos (d : ℕ) : 0 < completionMomentOrder d := by
  unfold completionMomentOrder
  omega

/-- The completion floor implies the older real-valued public moment hypothesis. -/
theorem oldMomentBound_of_completion {d m : ℕ} (hm : completionMomentOrder d ≤ m) :
    (d : ℝ) + 4 < (m : ℝ) := by
  have hnat : d + 5 ≤ m := by
    unfold completionMomentOrder at hm
    omega
  exact_mod_cast hnat

/-- The finite moment budget needed by the completion endpoint estimates. -/
theorem completionMomentBudget {d m : ℕ} (hm : completionMomentOrder d ≤ m) :
    2 * (d / 2 + 2) + 2 + (d / 2 + 1) ≤ m := by
  unfold completionMomentOrder at hm
  omega

/-- At the completion floor, the scattering range `m - 1` has its required successor. -/
theorem completionScatteringRange {d m : ℕ} (hm : completionMomentOrder d ≤ m) :
    (m - 1) + 1 ≤ m := by
  have hmpos : 0 < m := lt_of_lt_of_le (completionMomentOrder_pos d) hm
  omega

end Limit

end LandauDamping
