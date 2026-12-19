import Conjectures.SquareLatticeSAW

/-!
# A sliding-turn bound for square-lattice self-avoiding walks (PS-04)

For nearest-neighbour self-avoiding walks on the integer square lattice, no three
consecutive turns can all be left or all be right, at any position. The allowed turn
sequences admit a weighted count that bounds the connective constant by 71/25.
The scaling exponent and amplitude are outside the scope of this bound.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- The first step has four choices, and the weighted turn count grows at most as 71/25. -/
theorem square_saw_count_sliding_turn_bound (n : ℕ) :
    17 * 25 ^ n * sawCount (n + 1) ≤ 100 * 71 ^ n := by
  sorry

/-- The square-lattice connective constant is at most 71/25. -/
theorem square_saw_connective_constant_le_seventy_one_div_twenty_five :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ 71 / 25 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  sorry

end Coelestis.SoftMatter
