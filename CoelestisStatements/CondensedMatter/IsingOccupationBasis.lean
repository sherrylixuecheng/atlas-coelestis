import CoelestisStatements.CondensedMatter.IsingOccupationSpectrum

/-!
# CD-23 · Occupation multiplicities, including zero modes

In the 2^n dimensional Fock representation each sign word contributes
one independent vector. Distinguish words by a single occupation operator,
even if the total energies agree. The characteristic polynomial therefore
counts every word once, with repeated factors for coincident energies.
-/

set_option autoImplicit false
open Matrix Polynomial
namespace Coelestis.CondensedMatter

/-- Sign convention for a mode label. -/
noncomputable def isingModeSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

/-- Exact many-body characteristic polynomial in a canonical Majorana frame. -/
theorem ising_occupation_charpoly {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (hd : Fintype.card d = 2 ^ n)
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) (ω : Fin n → ℂ) :
    (∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))).charpoly =
      ∏ a : Fin n → Fin 2, (X - C (∑ j, ω j * isingModeSign (a j))) := by
  sorry

end Coelestis.CondensedMatter
