import Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness

/-!
# MD-10 · Virial separation for planar Lennard–Jones minimizers

In reduced units (unit pair equilibrium distance and unit well depth), every collision-free
global minimizer for five, six or seven labeled planar particles has all pair distances
strictly greater than 0.8859, 0.862 or 0.8427, respectively. Differentiability on the
collision-free domain gives stationarity. The virial identity bounds the square of a
selected inverse sixth power after subtracting a constant center. For five particles the
shift also uses the rational trial energy upper bound.

The results concern separation for any attained minimizer. Attainment, graph exclusion
and classification of minimizers remain open here.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist unorderedPairs)
open GeneralRigidityUniqueness (GlobalMinimizer Stationary)
open LJ2DSeparationAndWitness (ljEnergy ljPair)
open scoped BigOperators Matrix.Norms.Frobenius

/-- The reduced planar Lennard–Jones energy is stationary at any global minimizer. -/
theorem lj2d_global_minimizer_stationary {N : ℕ} (X : Config 2 N)
    (hmin : GlobalMinimizer (ljEnergy 2 N) X) : Stationary (ljEnergy 2 N) X := by
  sorry

theorem lj2d_5_global_minimizer_separation_virial (X : Config 2 5)
    (hmin : GlobalMinimizer (ljEnergy 2 5) X) :
    ∀ i j, i ≠ j → (8859 / 10000 : ℝ) ^ 2 < sqDist X i j := by
  sorry

theorem lj2d_6_global_minimizer_separation_virial (X : Config 2 6)
    (hmin : GlobalMinimizer (ljEnergy 2 6) X) :
    ∀ i j, i ≠ j → (862 / 1000 : ℝ) ^ 2 < sqDist X i j := by
  sorry

theorem lj2d_7_global_minimizer_separation_virial (X : Config 2 7)
    (hmin : GlobalMinimizer (ljEnergy 2 7) X) :
    ∀ i j, i ≠ j → (8427 / 10000 : ℝ) ^ 2 < sqDist X i j := by
  sorry

end Coelestis.ClassicalDynamics
