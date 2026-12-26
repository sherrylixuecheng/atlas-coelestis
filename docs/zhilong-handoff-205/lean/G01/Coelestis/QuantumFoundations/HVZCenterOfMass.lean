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

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Filter Topology Finset

/-- A finite-dimensional subspace invariant under weakly vanishing isometries is zero. -/
theorem eq_bot_of_weakly_vanishing_isometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (U : ℕ → H →ₗᵢ[ℂ] H) (hInv : ∀ n, ∀ x ∈ V, U n x ∈ V)
    (hWeak : ∀ x y : H, Tendsto (fun n => inner ℂ y (U n x)) atTop (𝓝 0)) : V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  let b := stdOrthonormalBasis ℂ V
  have hsum : ∀ n, ∑ i, ‖inner ℂ (b i : H) (U n x)‖ ^ 2 = ‖x‖ ^ 2 := by
    intro n
    have h := b.sum_sq_norm_inner_right ⟨U n x, hInv n x hx⟩
    simpa [Submodule.coe_inner, (U n).norm_map] using h
  have hlim : Tendsto (fun n => ∑ i, ‖inner ℂ (b i : H) (U n x)‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i _ => ((hWeak x (b i : H)).norm.pow 2)
    simpa using h
  have hconst : Tendsto (fun _ : ℕ => ‖x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hsum] using hlim
  have hzero : ‖x‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hzero)

/-- An operator commuting with weakly vanishing isometries has no nonzero finite-dimensional
eigenspace. -/
theorem eigenspace_eq_bot_of_weakly_vanishing_symmetry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : Module.End ℂ H) (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace A μ)]
    (U : ℕ → H →ₗᵢ[ℂ] H) (hComm : ∀ n x, A (U n x) = U n (A x))
    (hWeak : ∀ x y : H, Tendsto (fun n => inner ℂ y (U n x)) atTop (𝓝 0)) :
    Module.End.eigenspace A μ = ⊥ := by
  refine eq_bot_of_weakly_vanishing_isometries _ U (fun n x hx => ?_) hWeak
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [hComm, hx, map_smul]

/-- One cluster: total plus internal kinetic symbol. The empty cluster is allowed. -/
theorem cluster_kinetic_split {ι : Type*} (s : Finset ι) (m p : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) :
    ∑ i ∈ s, p i ^ 2 / (2 * m i) =
      (∑ i ∈ s, p i) ^ 2 / (2 * ∑ i ∈ s, m i) +
        ∑ i ∈ s, (p i - m i / (∑ j ∈ s, m j) * ∑ j ∈ s, p j) ^ 2 / (2 * m i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hM : 0 < ∑ i ∈ s, m i := Finset.sum_pos hm hs
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∑ i ∈ s, m i := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∑ i ∈ s, p i := ⟨_, rfl⟩
  rw [← hMdef] at hM
  rw [← hMdef, ← hPdef]
  have hterm : ∀ i ∈ s, (p i - m i / M * P) ^ 2 / (2 * m i) =
      p i ^ 2 / (2 * m i) + (p i * (-(P / M)) + m i * (P ^ 2 / (2 * M ^ 2))) := by
    intro i hi
    have hi0 : m i ≠ 0 := (hm i hi).ne'
    have hM0 : M ≠ 0 := hM.ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← hMdef, ← hPdef]
  have hM0 : M ≠ 0 := hM.ne'
  have hcancel : P ^ 2 / (2 * M) + (P * (-(P / M)) + M * (P ^ 2 / (2 * M ^ 2))) = 0 := by
    field_simp
    ring
  linarith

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
  intro clusterMass clusterMomentum
  have hMass : ∀ k ∈ (Finset.univ : Finset κ), 0 < clusterMass k := by
    intro k _
    obtain ⟨i, hi⟩ := hc k
    exact Finset.sum_pos (fun j _ => hm j) ⟨i, by simp [hi]⟩
  have hOuter := cluster_kinetic_split Finset.univ clusterMass clusterMomentum hMass
  have sM : ∑ k, clusterMass k = ∑ i, m i := Finset.sum_fiberwise Finset.univ c m
  have sP : ∑ k, clusterMomentum k = ∑ i, p i := Finset.sum_fiberwise Finset.univ c p
  rw [sM, sP] at hOuter
  rw [← hOuter, ← Finset.sum_add_distrib,
    ← Finset.sum_fiberwise Finset.univ c fun i => p i ^ 2 / (2 * m i)]
  exact Finset.sum_congr rfl fun k _ => cluster_kinetic_split _ m p fun i _ => hm i

end Coelestis.QuantumFoundations
