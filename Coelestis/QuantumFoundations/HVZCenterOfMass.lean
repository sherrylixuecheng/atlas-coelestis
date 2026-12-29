import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QM-14 · Why the center of mass must be removed, and the kinetic split of a cluster partition

If isometries `U n` preserve a finite-dimensional subspace and tend weakly to zero, that subspace
is zero. Translations along a diverging sequence tend weakly to zero on `L²`, so a
translation-invariant many-body operator has no eigenspace of finite nonzero dimension: its
discrete spectrum is empty before the center-of-mass motion is separated. The abstract statement
takes the weak convergence as a hypothesis.

For an arbitrary partition into nonempty clusters with positive masses the kinetic symbol is the
sum of the total, cluster-relative and internal parts. This generalizes the two-cluster identity
`hvz_two_cluster_kinetic_split`.

Proof idea: in an orthonormal basis of the subspace the squared norm of `U n x` is a finite sum
of squared coefficients, each tending to zero, while it equals `‖x‖²`. The kinetic split expands
the square on each fibre.

Not covered: the location of the essential spectrum, i.e. the general HVZ theorem.
Catalogue id QM-14.

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Filter Topology Finset

/-- A finite-dimensional subspace invariant under weakly vanishing isometries is zero. -/
theorem eq_bot_of_weakly_vanishing_isometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (U : ℕ → H →ₗᵢ[ℂ] H) (hInv : ∀ n, ∀ x ∈ V, U n x ∈ V)
    (hWeak : ∀ x y : H, Tendsto (fun n => inner ℂ y (U n x)) atTop (𝓝 0)) : V = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  let b := stdOrthonormalBasis ℂ V
  let ux (n : ℕ) : V := ⟨U n x, hInv n x hx⟩
  have hCoefficients (i : Fin (Module.finrank ℂ V)) :
      Tendsto (fun n => ‖inner ℂ (b i) (ux n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hWeak x (b i : V)).norm.pow 2)
  have hSum : Tendsto (fun n => ∑ i, ‖inner ℂ (b i) (ux n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hCoefficients i)
  have hConstant (n : ℕ) : (∑ i, ‖inner ℂ (b i) (ux n)‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right]
    change ‖U n x‖ ^ 2 = ‖x‖ ^ 2
    rw [(U n).norm_map]
  simp only [hConstant] at hSum
  have hZero : (‖x‖ : ℝ) ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hSum
  simpa only [Submodule.mem_bot] using (norm_eq_zero.mp (sq_eq_zero_iff.mp hZero) : x = 0)

/-- An operator commuting with weakly vanishing isometries has no nonzero finite-dimensional
eigenspace. -/
theorem eigenspace_eq_bot_of_weakly_vanishing_symmetry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : Module.End ℂ H) (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace A μ)]
    (U : ℕ → H →ₗᵢ[ℂ] H) (hComm : ∀ n x, A (U n x) = U n (A x))
    (hWeak : ∀ x y : H, Tendsto (fun n => inner ℂ y (U n x)) atTop (𝓝 0)) :
    Module.End.eigenspace A μ = ⊥ := by
  apply eq_bot_of_weakly_vanishing_isometries _ U _ hWeak
  intro n x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [hComm, hx, map_smul]

/-- One cluster: total plus internal kinetic symbol. The empty cluster is allowed. -/
theorem cluster_kinetic_split {ι : Type*} (s : Finset ι) (m p : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) :
    ∑ i ∈ s, p i ^ 2 / (2 * m i) =
      (∑ i ∈ s, p i) ^ 2 / (2 * ∑ i ∈ s, m i) +
        ∑ i ∈ s, (p i - m i / (∑ j ∈ s, m j) * ∑ j ∈ s, p j) ^ 2 / (2 * m i) := by
  classical
  by_cases hEmpty : s = ∅
  · simp [hEmpty]
  let mass := ∑ i ∈ s, m i
  let momentum := ∑ i ∈ s, p i
  let velocity := momentum / mass
  have hMass : 0 < mass := Finset.sum_pos hm (Finset.ne_empty_iff_nonempty.mp hEmpty)
  have hExpansion (i : ι) (hi : i ∈ s) :
      (p i - m i / mass * momentum) ^ 2 / (2 * m i) =
        p i ^ 2 / (2 * m i) - velocity * p i + (velocity ^ 2 / 2) * m i := by
    dsimp [velocity]
    field_simp [(hm i hi).ne', hMass.ne']
    ring
  change _ = momentum ^ 2 / (2 * mass) +
    ∑ i ∈ s, (p i - m i / mass * momentum) ^ 2 / (2 * m i)
  rw [Finset.sum_congr rfl hExpansion, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  change _ = momentum ^ 2 / (2 * mass) +
    ((∑ i ∈ s, p i ^ 2 / (2 * m i)) - velocity * momentum + velocity ^ 2 / 2 * mass)
  dsimp [velocity]
  field_simp [hMass.ne']
  ring

/-- Total, cluster-relative and internal kinetic symbols for an arbitrary partition `c` of the
particles into nonempty clusters. -/
theorem partition_kinetic_split {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → κ) (hc : Function.Surjective c) (m p : ι → ℝ) (hm : ∀ i, 0 < m i) :
    let clusterMass := fun k => ∑ i with c i = k, m i
    let clusterMomentum := fun k => ∑ i with c i = k, p i
    ∑ i, p i ^ 2 / (2 * m i) =
      (∑ i, p i) ^ 2 / (2 * ∑ i, m i) +
      ∑ k, (clusterMomentum k - clusterMass k / (∑ i, m i) * ∑ i, p i) ^ 2 /
        (2 * clusterMass k) +
      ∑ k, ∑ i with c i = k,
        (p i - m i / clusterMass k * clusterMomentum k) ^ 2 / (2 * m i) := by
  classical
  dsimp only
  have hMass : (∑ k, ∑ i with c i = k, m i) = ∑ i, m i :=
    Finset.sum_fiberwise Finset.univ c m
  have hMomentum : (∑ k, ∑ i with c i = k, p i) = ∑ i, p i :=
    Finset.sum_fiberwise Finset.univ c p
  have hClusterMass (k : κ) : 0 < ∑ i with c i = k, m i := by
    obtain ⟨i, hi⟩ := hc k
    exact Finset.sum_pos (fun j _ => hm j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hClusters := cluster_kinetic_split Finset.univ
    (fun k => ∑ i with c i = k, m i) (fun k => ∑ i with c i = k, p i) (fun k _ => hClusterMass k)
  rw [hMass, hMomentum] at hClusters
  rw [← Finset.sum_fiberwise Finset.univ c (fun i => p i ^ 2 / (2 * m i))]
  have hWithin (k : κ) := cluster_kinetic_split (Finset.univ.filter (fun i => c i = k))
    m p (fun i _ => hm i)
  simp_rw [hWithin, Finset.sum_add_distrib]
  rw [hClusters, add_assoc]

end Coelestis.QuantumFoundations
