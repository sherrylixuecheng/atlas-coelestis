import CoelestisStatements.ClassicalDynamics.LJClusterSeparation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Unconditional optimality of unit simplices for Lennard-Jones clusters (MD-10)

Theory: the reduced pair energy is at least `-1`, with equality exactly at unit distance. If some
configuration has all pair distances equal to one, its energy `-C(N, 2)` is the global minimum
and the global minimizers are exactly the collision-free configurations with unit distances.
Assumptions: the reduced potential `q⁻⁶ - 2 q⁻³` in the squared distance `q`.
Results: the energy characterization, global optimality, and the regular tetrahedron `d = 3`,
`N = 4` without any certificate hypothesis.
Proof sketch: a sum of nonnegative terms `pair energy + 1` vanishes termwise.
Not covered: `N ≥ d + 2`, in particular LJ8 and the planar clusters `N = 4, …, 7`.
Catalogue id: MD-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist)
open GeneralRigidityUniqueness (GlobalMinimizer)
open LJ2DSeparationAndWitness (ljEnergy ljPair)
open scoped BigOperators

/-- A collision-free cluster has energy `-C(N, 2)` exactly when all distances are one. -/
theorem ljCluster_energy_eq_pair_bound_iff {d N : ℕ} (X : Config d N)
    (hFree : CollisionFree X) :
    ljEnergy d N X = -(N.choose 2 : ℝ) ↔ ∀ i j, i ≠ j → sqDist X i j = 1 := by
  sorry

/-- A configuration with all distances one is a global minimizer, and it determines all others:
global minimizers are exactly the collision-free configurations with unit distances. -/
theorem ljCluster_unit_simplex_global_minimizers {d N : ℕ} {X : Config d N}
    (hUnit : ∀ i j, i ≠ j → sqDist X i j = 1) :
    GlobalMinimizer (ljEnergy d N) X ∧
      ∀ Y : Config d N, GlobalMinimizer (ljEnergy d N) Y ↔ ∀ i j, i ≠ j → sqDist Y i j = 1 := by
  sorry

/-- The regular tetrahedron with unit edges, on alternate vertices of a cube. -/
noncomputable def unitTetrahedron : Config 3 4 :=
  let s := Real.sqrt 2 / 4
  ![![s, s, s], ![s, -s, -s], ![-s, s, -s], ![-s, -s, s]]

/-- The regular tetrahedron is a global minimizer of the four-particle cluster in space, with
energy `-6`, and every global minimizer has all six distances equal to one. -/
theorem lj3d_4_global_minimizers :
    GlobalMinimizer (ljEnergy 3 4) unitTetrahedron ∧ ljEnergy 3 4 unitTetrahedron = -6 ∧
      ∀ Y : Config 3 4, GlobalMinimizer (ljEnergy 3 4) Y ↔
        ∀ i j, i ≠ j → sqDist Y i j = 1 := by
  sorry

end Coelestis.ClassicalDynamics
