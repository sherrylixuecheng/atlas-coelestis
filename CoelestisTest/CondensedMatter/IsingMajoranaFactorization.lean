import Coelestis.CondensedMatter.IsingMajoranaFactorization

/-! CD-23 · Factor the one-site coefficient and recover a signed energy. -/

set_option autoImplicit false
open Matrix Fermionic
open scoped BigOperators

namespace Coelestis.CondensedMatter

example (h : ℂ) :
    ∃ x : FockIndex 1 → ℂ, x ≠ 0 ∧ (h • pauliZ 0) *ᵥ x = h • x := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => -h
  let U : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 1
  have hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0 := by
    intro j k
    have hjk : j = k := Subsingleton.elim _ _
    simp [U, hjk, Fin.sum_univ_one]
  have hA : ∀ i k, A i k = ∑ j : Fin 1, (-h) * (U i j * U k j) := by
    simp [A, U, Fin.sum_univ_one]
  have hmix : isingMixedMajorana A = h • pauliZ 0 := by
    have hfield := ising_open_chain_mixed_majorana (n := 1) (fun _ => h)
      (fun b => Fin.elim0 b) (fun b => Fin.elim0 b) (fun b => Fin.elim0 b) (fun b => Fin.elim0 b)
    have hA' : A = fun i k => if i = k then -h else 0 := by
      funext i k; simp [A, Subsingleton.elim i k]
    rw [hA']
    simpa using hfield
  rw [← hmix]
  exact (ising_mixed_majorana_spectrum A U U (fun _ => -h) hU hU hA h).mpr
    ⟨fun _ => -1, fun _ => Or.inr rfl, by simp [Fin.sum_univ_one]⟩

end Coelestis.CondensedMatter

open Matrix Coelestis.CondensedMatter
open scoped Matrix BigOperators

namespace MFTest
open Fermionic

private theorem one_orth : ∀ j k : Fin 2,
    ∑ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * (1 : Matrix (Fin 2) (Fin 2) ℂ) i k =
      if j = k then 1 else 0 := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply]

private theorem diag_eq : ∀ i k : Fin 2,
    (Matrix.diagonal ![(3 : ℂ), -5]) i k =
      ∑ j, ![(3 : ℂ), -5] j * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) k j) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.one_apply, Matrix.diagonal]

-- Two modes with frequencies 3 and -5: E = 3·(-1) + (-5)·(-1) = 2 is in the spectrum, 1 is not.
example : ∃ x : FockIndex 2 → ℂ, x ≠ 0 ∧
    isingMixedMajorana (Matrix.diagonal ![(3 : ℂ), -5]) *ᵥ x = (2 : ℂ) • x :=
  (ising_mixed_majorana_spectrum _ 1 1 ![3, -5] one_orth one_orth diag_eq 2).mpr
    ⟨fun _ => -1, fun _ => Or.inr rfl, by simp [Fin.sum_univ_two]; norm_num⟩

example : ¬ ∃ x : FockIndex 2 → ℂ, x ≠ 0 ∧
    isingMixedMajorana (Matrix.diagonal ![(3 : ℂ), -5]) *ᵥ x = (1 : ℂ) • x := by
  rw [ising_mixed_majorana_spectrum _ 1 1 ![3, -5] one_orth one_orth diag_eq 1]
  rintro ⟨s, hs, hE⟩
  simp only [Fin.sum_univ_two] at hE
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
    · rw [h0, h1] at hE
      norm_num at hE

end MFTest
