import Englib.Resources.Nuclear.PointKinetics
import Mathlib.Topology.Order.IntermediateValue

/-!
# NP-27 · Nonnegative inverse of a finite real rational sum

Consider the scalar function A x + Σᵢ Bᵢ x/(x+Cᵢ) with A and Cᵢ
positive and Bᵢ nonnegative. The imported monotonicity result gives
uniqueness, and continuity plus the lower linear comparison give existence
by the intermediate value theorem. This is a theorem about a real
function on the nonnegative half-line.
-/

namespace Coelestis.NuclearPhysics

open Englib.Nuclear Set

/-- Every nonnegative level has one nonnegative preimage under the imported rational sum. -/
theorem rational_sum_existsUnique_nonnegative {ι : Type} [Fintype ι]
    (D : Delayed ι) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ D.inhour x = y := by
  sorry

end Coelestis.NuclearPhysics
