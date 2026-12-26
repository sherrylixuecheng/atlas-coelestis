import Coelestis.ClassicalDynamics.LJClusterSeparation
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
  have hShift : (∑ p ∈ GeneralSoundnessKernel.unorderedPairs N,
      (ljPair (sqDist X p.1 p.2) + 1)) = ljEnergy d N X + (N.choose 2 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, GeneralSoundnessKernel.unordered_pairs_card,
      nsmul_eq_mul, mul_one]
    rfl
  have hTerm : ∀ p ∈ GeneralSoundnessKernel.unorderedPairs N,
      0 ≤ ljPair (sqDist X p.1 p.2) + 1 := by
    intro p _
    linarith [LJ2DSeparationAndWitness.ljPair_ge_neg_one (sqDist X p.1 p.2)]
  constructor
  · intro hEnergy
    have hZero : (∑ p ∈ GeneralSoundnessKernel.unorderedPairs N,
        (ljPair (sqDist X p.1 p.2) + 1)) = 0 := by
      rw [hShift, hEnergy]
      ring
    have hEach := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hZero
    have hOrdered : ∀ i j, i < j → sqDist X i j = 1 := by
      intro i j hij
      have hMem : (i, j) ∈ GeneralSoundnessKernel.unorderedPairs N :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hPair : ljPair (sqDist X i j) + 1 = 0 := hEach (i, j) hMem
      exact (LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff (hFree i j hij.ne)).mp
        (by linarith)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hOrdered i j hlt
    · have hSymm : sqDist X i j = sqDist X j i := by
        unfold sqDist
        exact Finset.sum_congr rfl fun k _ => sub_sq_comm _ _
      rw [hSymm]
      exact hOrdered j i hgt
  · intro hUnit
    have hZero : (∑ p ∈ GeneralSoundnessKernel.unorderedPairs N,
        (ljPair (sqDist X p.1 p.2) + 1)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [hUnit p.1 p.2 hlt.ne]
      norm_num [ljPair]
    rw [hShift] at hZero
    linarith

/-- A configuration with all distances one is a global minimizer, and it determines all others:
global minimizers are exactly the collision-free configurations with unit distances. -/
theorem ljCluster_unit_simplex_global_minimizers {d N : ℕ} {X : Config d N}
    (hUnit : ∀ i j, i ≠ j → sqDist X i j = 1) :
    GlobalMinimizer (ljEnergy d N) X ∧
      ∀ Y : Config d N, GlobalMinimizer (ljEnergy d N) Y ↔ ∀ i j, i ≠ j → sqDist Y i j = 1 := by
  have hMin (Y : Config d N) (hY : ∀ i j, i ≠ j → sqDist Y i j = 1) :
      GlobalMinimizer (ljEnergy d N) Y := by
    have hFree : CollisionFree Y := by
      intro i j hij
      rw [hY i j hij]
      exact one_pos
    refine ⟨hFree, fun Z _ => ?_⟩
    rw [(ljCluster_energy_eq_pair_bound_iff Y hFree).mpr hY]
    exact ljCluster_energy_lower_bound Z
  refine ⟨hMin X hUnit, fun Y => ⟨fun hY => ?_, hMin Y⟩⟩
  have hX := hMin X hUnit
  have hXEnergy := (ljCluster_energy_eq_pair_bound_iff X hX.1).mpr hUnit
  have hUpper := hY.2 X hX.1
  have hLower := ljCluster_energy_lower_bound Y
  exact (ljCluster_energy_eq_pair_bound_iff Y hY.1).mp (by linarith)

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
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hUnit : ∀ i j, i ≠ j → sqDist unitTetrahedron i j = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [sqDist, unitTetrahedron, Fin.sum_univ_three]
         nlinarith [hs])
  have hAll := ljCluster_unit_simplex_global_minimizers hUnit
  refine ⟨hAll.1, ?_, hAll.2⟩
  rw [(ljCluster_energy_eq_pair_bound_iff unitTetrahedron hAll.1.1).mpr hUnit]
  norm_num [Nat.choose]

end Coelestis.ClassicalDynamics
