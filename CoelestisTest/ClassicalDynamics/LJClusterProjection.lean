import Coelestis.ClassicalDynamics.LJClusterProjection

/-!
# MD-10 · Projected-force separation checks

A collinear configuration realizes the full attraction projection factor at an axis
of length 0.88 and a unit incident distance. The Cs trial configuration witnesses
collision freedom and the energy sublevel used in the estimate.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation

private noncomputable def lineConfiguration : Config 8 := fun i a =>
  if a = 0 then (if i = 1 then -(22 / 25 : ℝ) else if i = 2 then 1 else i.val) else 0

example : sqDist lineConfiguration 0 1 = (22 / 25 : ℝ) ^ 2 ∧
    sqDist lineConfiguration 0 2 = 1 ∧ sqDist lineConfiguration 0 1 ≤ sqDist lineConfiguration 0 2 := by
  norm_num [lineConfiguration, sqDist, Fin.sum_univ_three] <;> decide

example : |coordDot (fun a => lineConfiguration 0 a - lineConfiguration 2 a)
      (fun a => lineConfiguration 0 a - lineConfiguration 1 a) / sqDist lineConfiguration 0 2| =
    (22 / 25 : ℝ) := by
  norm_num [lineConfiguration, coordDot, sqDist, Fin.sum_univ_three] <;> decide

example : ∃ X : Config 8, CollisionFree X ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  obtain ⟨hfree, hE⟩ := lj8_Cs_witness_upper_bound
  exact ⟨csConfig, hfree, hE.le⟩

end Coelestis.ClassicalDynamics
