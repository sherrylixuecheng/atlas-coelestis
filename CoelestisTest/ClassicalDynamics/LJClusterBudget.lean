import Coelestis.ClassicalDynamics.LJClusterBudget

/-!
# MD-10 · Energy-weighted axial force budget checks

The quadratic touches the positive pair virial at inverse sixth power `4` and the
negative branch at `4/7`. The scalar two-endpoint budget admits the unit-distance term.
The Cs trial configuration witnesses the collision-free eight-particle energy sublevel.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation

example : |(4 : ℝ) ^ 2 - 4| = (25 / 24 : ℝ) * (4 - 16 / 25) ^ 2 + 6 / 25 := by
  norm_num

example : |(4 / 7 : ℝ) ^ 2 - 4 / 7| =
    (25 / 24 : ℝ) * (4 / 7 - 16 / 25) ^ 2 + 6 / 25 := by
  norm_num

example : (1 : ℝ) < (((2173 / 2500 : ℝ) ^ 2)⁻¹) ^ 3 := by
  apply lj8_inverse_distance_lt_of_force_budget
  norm_num [LJ8RigidityUniqueness.energyUpper]

example : ∃ X : Config 8, CollisionFree X ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  obtain ⟨hfree, hE⟩ := lj8_Cs_witness_upper_bound
  exact ⟨csConfig, hfree, hE.le⟩

end Coelestis.ClassicalDynamics
