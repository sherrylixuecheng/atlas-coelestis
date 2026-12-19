import CoelestisStatements.QuantumFieldTheory.GoldstoneSoftExcitations

/-!
# QF-11 · Boundary estimate for the finite-volume charge sum rule

In a finite energy eigenbasis with ground energy shifted to zero, the
ground-state expectation of the charge double commutator is twice the
energy-weighted charge strength. In a local decomposition, only terms not
commuting with the cutoff charge contribute. A bound per boundary term
therefore gives a quantitative soft-excitation criterion. The commuting
interior terms and the boundary term bound are Hamiltonian hypotheses.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.QuantumFieldTheory

/-- The double commutator is linear in its Hamiltonian argument. -/
def goldstoneDoubleComm {ι : Type*} [Fintype ι]
    (Q H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Q * (H * Q - Q * H) - (H * Q - Q * H) * Q

/-- The spectral first moment is determined by the double commutator. -/
theorem goldstone_double_comm_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o)) :
    (goldstoneDoubleComm Q (Matrix.diagonal (fun i => (E i : ℂ))) o o).re =
      2 * ∑ i, E i * ‖Q i o‖ ^ 2 := by
  sorry

/-- Only the terms failing to commute with the cutoff charge can contribute.
The boundary set need only contain these terms. -/
theorem goldstone_boundary_charge_moment {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o))
    (sites boundary : Finset X) (H : X → Matrix ι ι ℂ) (K : ℝ)
    (hH : (∑ x ∈ sites, H x) = Matrix.diagonal (fun i => (E i : ℂ)))
    (hLocal : ∀ x ∈ sites, x ∉ boundary → H x * Q = Q * H x)
    (hBound : ∀ x ∈ sites, x ∈ boundary →
      (goldstoneDoubleComm Q (H x) o o).re ≤ K) :
    2 * (∑ i, E i * ‖Q i o‖ ^ 2) ≤ ((sites.filter (· ∈ boundary)).card : ℝ) * K := by
  sorry

/-- A boundary budget small compared with the observed pairing rules out
a joint spectral gap at the specified energy threshold. -/
theorem goldstone_soft_of_boundary_budget {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o)) (hCenter : Q o o = 0)
    (hE : ∀ i, i ≠ o → 0 < E i)
    (sites boundary : Finset X) (H : X → Matrix ι ι ℂ) (K : ℝ)
    (hH : (∑ x ∈ sites, H x) = Matrix.diagonal (fun i => (E i : ℂ)))
    (hLocal : ∀ x ∈ sites, x ∉ boundary → H x * Q = Q * H x)
    (hBound : ∀ x ∈ sites, x ∈ boundary →
      (goldstoneDoubleComm Q (H x) o o).re ≤ K)
    (a : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (((sites.filter (· ∈ boundary)).card : ℝ) * K) * (∑ i, ‖a i‖ ^ 2) <
      2 * (δ * ‖∑ i, Q i o * a i‖ ^ 2)) :
    ∃ i, 0 < E i ∧ E i < δ ∧ Q i o * a i ≠ 0 := by
  sorry

end Coelestis.QuantumFieldTheory
