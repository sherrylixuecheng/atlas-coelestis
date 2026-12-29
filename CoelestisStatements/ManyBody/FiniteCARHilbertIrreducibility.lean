import CoelestisStatements.ManyBody.FiniteCARMajoranaUniversal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MB-02 · Irreducibility in the finite-mode CAR multiplicity decomposition

A nonzero complex Hilbert space carries finitely many bounded, self-adjoint
Majorana generators squaring to the identity and anticommuting in distinct
labels. Given a unitary intertwiner with the Jordan–Wigner matrices on the
finite occupation index and acting identically on each multiplicity copy,
the closed invariant subspaces are trivial exactly when the multiplicity
space is one-dimensional.

The ordered Majorana monomials span the full matrix algebra. Matrix units
then extract each coordinate and move it to any other. Conversely a proper
closed subspace of the multiplicity space gives a proper closed invariant
subspace in the Hilbert sum by imposing that condition on every coordinate.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

/-- A nonzero finite-mode representation is irreducible exactly at multiplicity one. -/
theorem finite_car_irreducible_iff_multiplicity_one {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (c : MajoranaIndex n → (H →L[ℂ] H)) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a))
    (K : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex n => K))
    (hU : ∀ a x i, U (c a x) i = ∑ j, majorana a i j • U x j) :
    (∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ a x, x ∈ S → c a x ∈ S) → S = ⊥ ∨ S = ⊤) ↔
    ∃ k : K, k ≠ 0 ∧ ∀ w : K, ∃ z : ℂ, z • k = w := by
  sorry

end Coelestis.ManyBody
