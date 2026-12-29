import FermionicLean.Fock.Monomial
import Mathlib.Algebra.Star.StarAlgHom

/-!
# MB-02 · The universal unital star algebra of finitely many fermionic modes

Take two self-adjoint Majorana generators per fermionic mode. Assume each generator
squares to the identity and distinct generators anticommute. The Jordan–Wigner
matrices then determine a unique unital complex star-algebra homomorphism into
the given algebra sending each matrix to its specified generator.

The argument uses the ordered Majorana monomial basis of the full matrix algebra.
The signs in reordering products follow from the two stated relations.
The number of fermionic modes is finite, including zero.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

/-- A finite Majorana family factors uniquely through the Jordan–Wigner full matrix algebra. -/
theorem finite_car_existsUnique_starAlgHom {n : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (c : MajoranaIndex n → A) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a)) :
    ∃! φ : Matrix (FockIndex n) (FockIndex n) ℂ →⋆ₐ[ℂ] A,
      ∀ a, φ (majorana a) = c a := by
  sorry

end Coelestis.ManyBody
