import Coelestis.CondensedMatter.IsingMajoranaFactorization

/-! CD-24 · Factor the one-site coefficient and recover a signed energy. -/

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
