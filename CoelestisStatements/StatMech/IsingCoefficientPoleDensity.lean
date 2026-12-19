import IsingDfinite.MainTheorems
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Perfect

/-!
# SM-35 · Density of the union of formal Ising coefficient poles

Assume the complex sector-sum data of the imported coefficient theorem.
Rational angles give a dense set of circle points of finite order. Removing
the identity leaves a dense set, and every remaining point is a primitive
root of some order k≥2. The imported theorem then makes it a simple pole
of the coefficient indexed by mMin k. This is a statement about the union
of individual coefficient poles. No summed function or physical
form-factor identification is assumed or constructed here.

The abstract sector-sum hypotheses are jointly satisfiable: a synthetic
model uses only the leading expression in each sector and only the z¹ slice.
-/

namespace Coelestis.StatMech

open Set Filter IsingDfinite

/-- Points at which some individual coefficient has a simple pole are dense in the unit circle. -/
theorem ising_coefficient_simple_poles_dense (D : SectorSumIsingData ℂ) :
    Dense {z : Circle | ∃ m : ℕ, HasPoleOfOrder (D.R m) (z : ℂ) 1} := by
  sorry

/-- SM-35.2: The sector-sum hypotheses have a synthetic complex model. -/
theorem sector_sum_ising_data_nonempty : Nonempty (SectorSumIsingData ℂ) := by
  sorry

end Coelestis.StatMech
