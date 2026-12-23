import Mathlib

/-!
# CD-23 · Occupation spectrum of the diagonal Majorana Hamiltonian

A canonical Majorana frame on a nonempty finite state space gives commuting
involutions (i L_j R_j). Projection onto their signed eigenspaces preserves
each energy eigenvalue. Applying one Majorana flips exactly its own sign, so
all sign patterns occur, even with zero or repeated frequencies. This is the
many-body step after transforming the quadratic coefficient matrix to its
diagonal form. Construction and transport of the canonical frame remain separate.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The commuting signed occupation observable for a Majorana pair. -/
noncomputable def isingOccupation {d : Type*} [Fintype d] (L R : Matrix d d ℂ) :
    Matrix d d ℂ := Complex.I • (L * R)

/-- Majorana relations give commuting occupation involutions and a sign flip on each mode. -/
theorem ising_occupation_car {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) :
    let T := fun j => isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
    (∀ j, T j * T j = 1) ∧
    (∀ j k, T j * T k = T k * T j) ∧
    (∀ j, T j * G (Sum.inl j) = -(G (Sum.inl j) * T j)) ∧
    (∀ j k, j ≠ k → T j * G (Sum.inl k) = G (Sum.inl k) * T j) := by
  sorry

/-- Every sign pattern has a nonzero joint occupation eigenvector. -/
theorem ising_joint_occupation_witness {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a))
    (s : Fin n → ℂ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    ∃ y : d → ℂ, y ≠ 0 ∧
      ∀ j, isingOccupation (G (Sum.inl j)) (G (Sum.inr j)) *ᵥ y = s j • y := by
  sorry

/-- The diagonal Majorana Hamiltonian has exactly the signed-mode energies. -/
theorem ising_occupation_spectrum {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) (ω : Fin n → ℂ) (E : ℂ) :
    let H := ∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
    (∃ x : d → ℂ, x ≠ 0 ∧ H *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j := by
  sorry

end Coelestis.CondensedMatter
