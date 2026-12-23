import Coelestis.CondensedMatter.IsingOccupationSpectrum
import FermionicLean.Fock.Majorana

/-! CD-23 · Match both signed energies of a physical one-site Majorana frame. -/

set_option autoImplicit false
open Matrix Fermionic
open scoped BigOperators

namespace Coelestis.CondensedMatter

private theorem one_site_majorana_sq (a : MajoranaIndex 1) : majorana a * majorana a = 1 := by
  have h := majorana_anticommute a a
  simp only [if_pos rfl] at h
  have h2 (A : Matrix (FockIndex 1) (FockIndex 1) ℂ) : (2 : ℂ) • A = A + A := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [← h2] at h
  exact smul_right_injective (M := Matrix (FockIndex 1) (FockIndex 1) ℂ)
    (show (2 : ℂ) ≠ 0 by norm_num) h

private theorem one_site_majorana_anti (a b : MajoranaIndex 1) (h : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [h] using majorana_anticommute a b

example (c : ℂ) :
    (∃ x : FockIndex 1 → ℂ, x ≠ 0 ∧
      (c • isingOccupation (majorana (Sum.inl 0)) (majorana (Sum.inr 0))) *ᵥ x = c • x) := by
  simpa [Fin.sum_univ_one] using
    (ising_occupation_spectrum majorana one_site_majorana_sq one_site_majorana_anti
      (fun _ => c) c).mpr ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [Fin.sum_univ_one]⟩

example (c : ℂ) :
    (∃ x : FockIndex 1 → ℂ, x ≠ 0 ∧
      (c • isingOccupation (majorana (Sum.inl 0)) (majorana (Sum.inr 0))) *ᵥ x = (-c) • x) := by
  simpa [Fin.sum_univ_one] using
    (ising_occupation_spectrum majorana one_site_majorana_sq one_site_majorana_anti
      (fun _ => c) (-c)).mpr ⟨fun _ => -1, fun _ => Or.inr rfl, by simp [Fin.sum_univ_one]⟩

end Coelestis.CondensedMatter

open Matrix Coelestis.CondensedMatter
open scoped Matrix BigOperators

namespace OSTest
open Fermionic

private theorem sq_two (a : MajoranaIndex 2) : majorana a * majorana a = 1 := by
  have h := majorana_anticommute a a
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective (M := Matrix (FockIndex 2) (FockIndex 2) ℂ)
    (show (2 : ℂ) ≠ 0 by norm_num) h

private theorem anti_two (a b : MajoranaIndex 2) (hne : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [hne] using majorana_anticommute a b

-- Two sites with frequencies 3 and -5: the occupation energy 3 - (-5) = 8 is attained.
example : ∃ x : FockIndex 2 → ℂ, x ≠ 0 ∧
    (∑ j, ![(3 : ℂ), -5] j • isingOccupation (majorana (Sum.inl j)) (majorana (Sum.inr j)))
      *ᵥ x = (8 : ℂ) • x :=
  (ising_occupation_spectrum majorana sq_two anti_two ![3, -5] 8).mpr
    ⟨![1, -1], fun j => by fin_cases j <;> simp, by simp [Fin.sum_univ_two]; norm_num⟩

end OSTest
