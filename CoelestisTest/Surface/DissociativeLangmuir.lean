import Coelestis.Surface.DissociativeLangmuir

/-!
# Tests for the dissociative Langmuir isotherm

1. **Known answer**: `K P = 1` gives `θ = 1/2`; `K P = 4` gives `θ = 2/3`.
2. **Non-vacuity of `dissociative_balance_iff`**: `k_a = k_d = P = 1` and `θ = 1/2` satisfy
   every hypothesis, the net rate vanishes, and the theorem recovers `θ = θ(K = 1, P = 1)`.
-/

namespace Coelestis.Surface.Test

open Coelestis.Surface

/-- Test 1. -/
example : dissociativeCoverage 1 1 = 1 / 2 ∧ dissociativeCoverage 4 1 = 2 / 3 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · norm_num [dissociativeCoverage]
  · norm_num [dissociativeCoverage, h4]

/-- Test 2. -/
example : dissociativeNetRate 1 1 1 (1 / 2) = 0 ∧ (1 / 2 : ℝ) = dissociativeCoverage (1 / 1) 1 := by
  have hNet : dissociativeNetRate 1 1 1 (1 / 2) = 0 := by norm_num [dissociativeNetRate]
  exact ⟨hNet, (dissociative_balance_iff one_pos one_pos zero_le_one (by norm_num)
    (by norm_num)).mp hNet⟩

end Coelestis.Surface.Test
