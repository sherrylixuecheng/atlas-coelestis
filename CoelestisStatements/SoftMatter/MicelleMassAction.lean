import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Monomer saturation in the mass-action model (PS-19)

Write the total surfactant concentration in units of the critical scale
as t=x+n xⁿ, with x the dimensionless monomer concentration. For fixed
t≥1 and sufficiently large aggregation number, x is below 1 and arbitrarily
close to it. The two-sided bound follows from exponential decay of the small-monomer branch.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- Every nonnegative mass-action family at or above the critical scale saturates at one. -/
theorem micelle_monomer_saturation (t : ℝ) (x : ℕ → ℝ) (hAbove : 1 ≤ t)
    (hX : ∀ n, 0 ≤ x n) (hBalance : ∀ n, t = x n + (n : ℝ) * x n ^ n) :
    Filter.Tendsto x Filter.atTop (𝓝 1) := by
  sorry

/-- The physical root exists and is unique for every nonnegative loading. -/
theorem micelle_unique (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∃! x : ℝ, 0 ≤ x ∧ t = x + (n : ℝ) * x ^ n := by
  sorry

/-- Below threshold the free monomer tends to the entire scaled loading. -/
theorem micelle_dilute_limit (t : ℝ) (x : ℕ → ℝ) (ht : 0 ≤ t) (hlt : t < 1)
    (hx : ∀ n, 0 ≤ x n) (hbal : ∀ n, t = x n + (n : ℝ) * x n ^ n) :
    Tendsto x atTop (𝓝 t) := by
  sorry

end Coelestis.SoftMatter
