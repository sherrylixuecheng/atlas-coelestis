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
  sorry

/-- An operator commuting with weakly vanishing isometries has no nonzero finite-dimensional
eigenspace. -/
theorem eigenspace_eq_bot_of_weakly_vanishing_symmetry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : Module.End ℂ H) (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace A μ)]
    (U : ℕ → H →ₗᵢ[ℂ] H) (hComm : ∀ n x, A (U n x) = U n (A x))
    (hWeak : ∀ x y : H, Tendsto (fun n => inner ℂ y (U n x)) atTop (𝓝 0)) :
    Module.End.eigenspace A μ = ⊥ := by
  sorry

/-- One cluster: total plus internal kinetic symbol. The empty cluster is allowed. -/
theorem cluster_kinetic_split {ι : Type*} (s : Finset ι) (m p : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) :
    ∑ i ∈ s, p i ^ 2 / (2 * m i) =
      (∑ i ∈ s, p i) ^ 2 / (2 * ∑ i ∈ s, m i) +
        ∑ i ∈ s, (p i - m i / (∑ j ∈ s, m j) * ∑ j ∈ s, p j) ^ 2 / (2 * m i) := by
  sorry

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
  sorry

end Coelestis.QuantumFoundations
