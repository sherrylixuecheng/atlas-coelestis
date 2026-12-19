import Coelestis.ClassicalDynamics.LJClusterSeparation

/-!
# MD-10 tests

The imported rational trial configurations witness all four sublevels. The unit equilateral
triangle attains the general pair-count lower bound at energy −3.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (CollisionFree sqDist)
open LJ2DSeparationAndWitness (ljEnergy)

example : ∀ i j : Fin 8, i ≠ j →
    (798 / 1000 : ℝ) ^ 2 < LJ8SoundnessKernel.sqDist LJ8UpperAndSeparation.csConfig i j := by
  obtain ⟨hfree, hE⟩ := LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  exact lj8_sublevel_separation _ hfree hE.le

example : ∀ i j : Fin 5, i ≠ j →
    (848 / 1000 : ℝ) ^ 2 < sqDist LJ2DSeparationAndWitness.lj5Config i j := by
  obtain ⟨hfree, hE⟩ := LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  exact lj2d_5_sublevel_separation _ hfree hE.le

example : ∀ i j : Fin 6, i ≠ j →
    (816 / 1000 : ℝ) ^ 2 < sqDist LJ2DSeparationAndWitness.lj6Config i j := by
  obtain ⟨hfree, hE⟩ := LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  exact lj2d_6_sublevel_separation _ hfree hE.le

example : ∀ i j : Fin 7, i ≠ j →
    (796 / 1000 : ℝ) ^ 2 < sqDist LJ2DSeparationAndWitness.lj7Config i j := by
  obtain ⟨hfree, hE⟩ := LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  exact lj2d_7_sublevel_separation _ hfree hE.le

example : CollisionFree LJ2DSeparationAndWitness.equilateralConfig ∧
    ljEnergy 2 3 LJ2DSeparationAndWitness.equilateralConfig = -(3 : ℝ) ∧
    ∀ X : GeneralSoundnessKernel.Config 2 3,
      ljEnergy 2 3 LJ2DSeparationAndWitness.equilateralConfig ≤ ljEnergy 2 3 X := by
  obtain ⟨hfree, hE⟩ := LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  refine ⟨hfree, hE, fun X => ?_⟩
  rw [hE]
  simpa [Nat.choose] using ljCluster_energy_lower_bound X

end Coelestis.ClassicalDynamics
