import Coelestis.ClassicalDynamics.LJClusterExistence

/-!
# MD-10 · Existence and the one-dimensional dimer

A unit dimer is collision-free and attains the well depth. Every global minimizer of the
one-dimensional two-particle energy therefore has energy −1.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist unorderedPairs)
open GeneralRigidityUniqueness (GlobalMinimizer)
open LJ2DSeparationAndWitness (ljEnergy ljPair)

private noncomputable def lineDimer : Config 1 2 := fun i _ => (i.val : ℝ)

private theorem lineDimer_free : CollisionFree lineDimer := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [sqDist, Fin.sum_univ_one, lineDimer] at *

private theorem lineDimer_energy : ljEnergy 1 2 lineDimer = -1 := by
  have hp : unorderedPairs 2 = {(0, 1)} := by decide
  rw [ljEnergy, hp, Finset.sum_singleton]
  norm_num [ljPair, sqDist, Fin.sum_univ_one, lineDimer]

example : ∃ X : Config 1 2, GlobalMinimizer (ljEnergy 1 2) X ∧ ljEnergy 1 2 X = -1 := by
  obtain ⟨X, hX⟩ := ljCluster_global_minimizer_exists (d := 1) (N := 2) (by decide)
  have hlo : -1 ≤ ljEnergy 1 2 X := by
    simpa [Nat.choose] using ljCluster_energy_lower_bound X
  refine ⟨X, hX, le_antisymm ?_ hlo⟩
  rw [← lineDimer_energy]
  exact hX.2 lineDimer lineDimer_free

end Coelestis.ClassicalDynamics
