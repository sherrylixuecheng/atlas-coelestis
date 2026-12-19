import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness
import Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation

/-!
# MD-10 · Axial force balance and separation in Lennard–Jones clusters

Use reduced units with unit equilibrium distance and unit well depth. A collision-free
global minimizer has vanishing translation derivative along each pair axis. For eight
particles the two endpoint force equations and the dilation virial identity bound the
repulsion of a shortest edge and give a distance lower bound of 0.865.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation
open scoped BigOperators Topology

/-- Global minimization among collision-free configurations implies axial stationarity. -/
theorem lj_axial_stationary_of_global_minimum {N : ℕ} (X : Config N)
    (hfree : CollisionFree X) (hmin : ∀ Y : Config N, CollisionFree Y → ljEnergy X ≤ ljEnergy Y)
    (i j : Fin N) :
    HasDerivAt
      (fun t => ljEnergy (translateParticle X i (fun a => X i a - X j a) t)) 0 0 := by
  sorry

theorem lj_sqDist_symm {N : ℕ} (X : Config N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  sorry

theorem projected_force_le_abs (X : Config 8) (i j k : Fin 8)
    (hshort : sqDist X i j ≤ sqDist X i k) (hpos : 0 < sqDist X i k) :
    (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) ≤
      12 * |(sqDist X i k)⁻¹ ^ 6 - (sqDist X i k)⁻¹ ^ 3| := by
  sorry

theorem global_minimum_dilation_stationary (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1 := by
  sorry

theorem two_endpoint_sum_le (X : Config 8) (i j : Fin 8) (hij : i < j)
    (weight : ℝ → ℝ) (hw : ∀ q, 0 ≤ weight q) :
    (∑ k ∈ (Finset.univ.erase i).erase j, weight (sqDist X i k)) +
      (∑ k ∈ (Finset.univ.erase j).erase i, weight (sqDist X j k)) ≤
      (∑ p ∈ unorderedPairs 8, weight (sqDist X p.1 p.2)) - weight (sqDist X i j) := by
  sorry

/-- The axial force and dilation virial budgets exclude distances at or below 0.865. -/
theorem lj8_global_minimizer_separation_force (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (173 / 200 : ℝ) ^ 2 < sqDist X i j := by
  sorry

end Coelestis.ClassicalDynamics
