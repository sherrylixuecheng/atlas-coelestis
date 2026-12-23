import Coelestis.CondensedMatter.IsingOccupationBasis
import FermionicLean.Fock.Majorana

/-! CD-23 · A vanishing single-mode frequency gives a double zero root. -/
open Matrix Fermionic Polynomial Coelestis.CondensedMatter

example : isingModeSign 0 = 1 ∧ isingModeSign 1 = -1 := by
  norm_num [isingModeSign]

example : (∑ j : Fin 1, (0 : ℂ) • isingOccupation
    (majorana (Sum.inl j)) (majorana (Sum.inr j))).charpoly = (X : ℂ[X]) ^ 2 := by
  have hs (a : MajoranaIndex 1) : majorana a * majorana a = 1 := by
    have h := majorana_anticommute a a
    rw [if_pos rfl, ← two_smul ℂ] at h
    exact smul_right_injective (M := Matrix (FockIndex 1) (FockIndex 1) ℂ)
      (show (2 : ℂ) ≠ 0 by norm_num) h
  have ha (a b : MajoranaIndex 1) (hne : a ≠ b) :
      majorana a * majorana b = -(majorana b * majorana a) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [hne] using majorana_anticommute a b
  rw [ising_occupation_charpoly (n := 1) (d := FockIndex 1) (by decide)
    majorana hs ha (fun _ => 0)]
  simp [Finset.prod_const, Fintype.card_fun]

open Matrix Coelestis.CondensedMatter
open scoped Matrix BigOperators

namespace OBTest
open Fermionic Polynomial

private theorem sq_one (a : MajoranaIndex 1) : majorana a * majorana a = 1 := by
  have h := majorana_anticommute a a
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective (M := Matrix (FockIndex 1) (FockIndex 1) ℂ)
    (show (2 : ℂ) ≠ 0 by norm_num) h

private theorem anti_one (a b : MajoranaIndex 1) (hne : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [hne] using majorana_anticommute a b

-- Single mode with frequency 3: characteristic polynomial (X - 3)(X + 3).
example : (∑ j : Fin 1, (3 : ℂ) • isingOccupation
    (majorana (Sum.inl j)) (majorana (Sum.inr j))).charpoly =
      (X - C 3) * (X - C (-3)) := by
  rw [ising_occupation_charpoly (n := 1) (d := FockIndex 1) (by decide)
    majorana sq_one anti_one (fun _ => 3)]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.prod_comp]
  simp [Fin.prod_univ_two, isingModeSign]

end OBTest
