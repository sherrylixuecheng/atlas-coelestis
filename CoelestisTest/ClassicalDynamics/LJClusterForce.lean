import Coelestis.ClassicalDynamics.LJClusterForce

/-!
# MD-10 · Axial stationarity witness

Two particles at unit distance attain the exact well depth and are stationary under
axial translation. The rational virial of an edge at distance 0.865 exceeds the
budget of a shortest edge of the eight-particle minimizer.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation

private noncomputable def unitDimer : Config 2 := ![![0, 0, 0], ![1, 0, 0]]

private theorem dimer_collisionFree : CollisionFree unitDimer := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [sqDist, Fin.sum_univ_three, unitDimer] at *

private theorem dimer_pairs : unorderedPairs 2 = {(0, 1)} := by
  decide

example : ljEnergy unitDimer = -1 := by
  rw [ljEnergy, dimer_pairs, Finset.sum_singleton]
  norm_num [ljPair, sqDist, Fin.sum_univ_three, unitDimer]

example :
    HasDerivAt (fun t => ljEnergy (translateParticle unitDimer 0
      (fun a => unitDimer 0 a - unitDimer 1 a) t)) 0 0 := by
  apply lj_axial_stationary_of_global_minimum unitDimer dimer_collisionFree _ 0 1
  intro Y _
  have hw : ljPair (sqDist unitDimer 0 1) = -1 := by
    norm_num [ljPair, sqDist, Fin.sum_univ_three, unitDimer]
  simpa only [ljEnergy, dimer_pairs, Finset.sum_singleton, hw] using
    (ljPair_ge_neg_one (sqDist Y 0 1))

example : (13 / 4 : ℝ) <
    (((173 / 200 : ℝ) ^ 2)⁻¹) ^ 6 - (((173 / 200 : ℝ) ^ 2)⁻¹) ^ 3 := by
  norm_num

end Coelestis.ClassicalDynamics
