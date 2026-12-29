import CoelestisStatements.DFT.OptimizedEffectivePotentialFock
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# DF-20 · Exchange-only lattice OEP from simple occupied eigenvalues

The Kohn–Sham Hamiltonian is the real symmetric matrix `H₀ + diag v`; `v` includes
the Hartree and exchange parts of the local potential. At the reference potential
an orthonormal eigenbasis is partitioned into occupied and virtual states. Each
occupied energy is distinct from the energy of every other basis vector. Virtual
energies may repeat. The interaction kernel `U` is symmetric.

Simple-eigenvalue perturbation theory constructs the normalized occupied
eigenpair branches through the reference eigenbasis. Their energies remain
distinct locally, so the occupied orbitals remain orthogonal. Completeness of
the reference basis and differentiation of the explicit Hartree–Fock energy
then give the lattice OEP equation at any local minimum of this branch energy.

The theorem addresses fixed occupations continued from the reference basis.
Existence of a local minimum, degenerate occupied eigenspaces, complex or
multiple spin channels, and the continuum equation are outside this version.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators ContDiff Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]
    [DecidableEq S] [DecidableEq O]

/-- A symmetric lattice Hamiltonian with simple occupied levels determines a locally
orthonormal, differentiable occupied branch. A local minimum of its Hartree–Fock
energy satisfies the exchange-only OEP equation. -/
theorem oep_equation_of_simple_occupied (H₀ U : Matrix S S ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (hUSym : ∀ x y, U x y = U y x)
    (v : S → ℝ) (b : OrthonormalBasis (O ⊕ A) ℝ (EuclideanSpace ℝ S))
    (e : O ⊕ A → ℝ)
    (hEig : ∀ j x, (∑ y, H₀ x y * b j y) + v x * b j x = e j * b j x)
    (hSimple : ∀ (i : O) (j : O ⊕ A), j ≠ Sum.inl i → e j ≠ e (Sum.inl i)) :
    ∃ (Φ : (S → ℝ) → O → S → ℝ) (Λ : (S → ℝ) → O → ℝ),
      (∀ i x, Φ v i x = b (Sum.inl i) x) ∧
      (∀ i, Λ v i = e (Sum.inl i)) ∧
      (∀ i x, ContDiffAt ℝ 1 (fun u => Φ u i x) v) ∧
      (∀ i, ContDiffAt ℝ 1 (fun u => Λ u i) v) ∧
      (∀ᶠ u in 𝓝 v, (∀ i x, (∑ y, H₀ x y * Φ u i y) + u x * Φ u i x = Λ u i * Φ u i x) ∧
        ∀ i j, ∑ x, Φ u i x * Φ u j x = if i = j then 1 else 0) ∧
      (IsLocalMin (fun u => oepFockEnergy H₀ U (Φ u)) v →
        ∀ x, ∑ y, oepKernel (fun i a z => b (Sum.inl i) z * b (Sum.inr a) z)
            (fun i => e (Sum.inl i)) (fun a => e (Sum.inr a)) x y * v y =
          oepExchangeSource (fun i a z => b (Sum.inl i) z * b (Sum.inr a) z)
            (fun i => e (Sum.inl i)) (fun a => e (Sum.inr a))
            (oepHxElement U (fun i x => b (Sum.inl i) x) (fun a x => b (Sum.inr a) x)) x) := by
  sorry

end Coelestis.DFT
