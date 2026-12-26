import Coelestis.ClassicalDynamics.LJSimplexOptimality

/-! MD-10 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist)
open GeneralRigidityUniqueness (GlobalMinimizer)
open LJ2DSeparationAndWitness (ljEnergy ljPair)

private def dimer : Config 1 2 := ![![0], ![1]]

private lemma dimer_unit : ∀ i j, i ≠ j → sqDist dimer i j = 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sqDist, dimer]

/-- Non-vacuity: the unit dimer on a line is a global minimizer. -/
example : GlobalMinimizer (ljEnergy 1 2) dimer :=
  (ljCluster_unit_simplex_global_minimizers dimer_unit).1

/-- Known answer: a pair at squared distance `2` has energy `-15/64`. -/
example : ljPair 2 = -(15 / 64) := by
  norm_num [ljPair]

end Coelestis.ClassicalDynamics
