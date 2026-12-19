import CoelestisStatements.CondensedMatter.IsingOccupationBasis
import CoelestisStatements.CondensedMatter.TransverseIsingJordanWigner

/-!
# CD-24 · Spectrum transport under a Majorana coefficient factorization

Orthogonal changes of the two Majorana families preserve the Clifford
relations. An entrywise factorization (A = U,\mathrm{diag}(\omega),V^T)
then gives the exact signed-sum energy spectrum of the original quadratic
Hamiltonian. The orthogonal factors and their diagonal coefficients are
explicit inputs. This result also applies to singular factorizations.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The left/right mixed Majorana quadratic Hamiltonian in the occupation sign convention. -/
noncomputable def isingMixedMajorana {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ :=
  ∑ i, ∑ j, A i j • isingOccupation (Fermionic.majorana (Sum.inl i))
    (Fermionic.majorana (Sum.inr j))

/-- Signed energy spectrum after factoring the physical coefficient matrix. -/
theorem ising_mixed_majorana_spectrum {n : ℕ}
    (A U V : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℂ)
    (hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0)
    (hV : ∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0)
    (hA : ∀ i k, A i k = ∑ j, ω j * (U i j * V k j)) (E : ℂ) :
    (∃ x : Fermionic.FockIndex n → ℂ, x ≠ 0 ∧ isingMixedMajorana A *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j := by
  sorry

/-- Multiplicities of all signed sums in the original spin representation. -/
theorem ising_mixed_majorana_charpoly {n : ℕ}
    (A U V : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℂ)
    (hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0)
    (hV : ∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0)
    (hA : ∀ i k, A i k = ∑ j, ω j * (U i j * V k j)) :
    (isingMixedMajorana A).charpoly =
      ∏ a : Fin n → Fin 2, (Polynomial.X -
        Polynomial.C (∑ j, ω j * isingModeSign (a j))) := by
  sorry

/-- The open-chain spin terms give a signed diagonal plus oriented bond entries. -/
theorem ising_open_chain_mixed_majorana {n : ℕ} (h : Fin n → ℂ)
    (J : Fin (n - 1) → ℂ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ b, (right b).val = (left b).val + 1) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      (if i = k then -h i else 0) + ∑ b, if i = right b ∧ k = left b then J b else 0
    isingMixedMajorana A =
      (∑ i, h i • Fermionic.pauliZ i) +
      (∑ b, J b • (Fermionic.pauliX (left b) * Fermionic.pauliX (right b))) := by
  sorry

end Coelestis.CondensedMatter
