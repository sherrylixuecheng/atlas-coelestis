import Coelestis.ManyBody.JordanWignerDirac
import FermionicLean.Fock.Majorana
import QM.ManyBody.Fock
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# MB-02 · The finite occupation matrices in the Jordan–Wigner bit basis

For an arbitrary finite number of ordered modes on complex Fock space, identify each bit
configuration with the set of its nonzero bits. The induced change of basis identifies
the occupation creation and annihilation matrices with the corresponding Dirac
linear combinations of Majorana Pauli strings. To compare entries, a bit flip adds an
unoccupied mode, and the preceding-mode product of PauliZ signs is the parity of the
occupied modes below it. The statement concerns the canonical finite representation.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic Matrix

/-- The bit configuration and occupied-set labels for the same orthonormal basis vector. -/
def jordanWignerOccupationEquiv (n : ℕ) : FockIndex n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun k => s k ≠ 0
  invFun s k := if k ∈ s then 1 else 0
  left_inv s := by
    funext k
    change (if k ∈ Finset.univ.filter (fun l => s l ≠ 0) then (1 : Fin 2) else 0) = s k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize s k = b
    fin_cases b <;> decide
  right_inv s := by
    ext k
    change k ∈ Finset.univ.filter (fun l => (if l ∈ s then (1 : Fin 2) else 0) ≠ 0) ↔
      k ∈ s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : k ∈ s <;> simp [h]

private lemma mem_occupation {n : ℕ} (u : FockIndex n) (j : Fin n) :
    j ∈ jordanWignerOccupationEquiv n u ↔ u j ≠ 0 := by
  simp [jordanWignerOccupationEquiv]

private lemma occupation_flip_of_empty {n : ℕ} (u : FockIndex n) (j : Fin n)
    (hj : u j = 0) :
    jordanWignerOccupationEquiv n (flip j u) = insert j (jordanWignerOccupationEquiv n u) := by
  ext k
  rw [Finset.mem_insert, mem_occupation, mem_occupation]
  by_cases hk : k = j
  · subst k
    simp [flip_apply_self, hj]
  · simp [flip_apply_ne hk, hk]

private lemma stringSign_eq_jwSign {n : ℕ} (j : Fin n) (u : FockIndex n) :
    stringSign j u = QM.ManyBody.jwSign j (jordanWignerOccupationEquiv n u) := by
  change stringSign j u = (-1 : ℂ) ^
    ((Finset.univ.filter fun k => u k ≠ 0).filter (· < j)).card
  rw [stringSign, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : u k = 0 <;> by_cases hlt : k < j <;> simp [bitSign, hk, hlt]

private lemma majorana_x_entry {n : ℕ} (j : Fin n) (u v : FockIndex n) :
    majorana (Sum.inl j) u v = if flip j u = v then stringSign j u else 0 := by
  rw [majorana, jwString_eq_diagonal, diagonal_mul, pauliX, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, flipPerm_apply]
  by_cases h : flip j u = v <;> simp [h]

/-- Relabeling the occupied-set basis as occupation bits gives both Dirac Pauli-string matrices. -/
theorem jordanWigner_occupation_matrices {n : ℕ} (j : Fin n) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (jordanWignerOccupationEquiv n).symm (QM.ManyBody.ann j) =
      (2 : ℂ)⁻¹ • (majorana (Sum.inl j) + Complex.I • majorana (Sum.inr j)) ∧
    Matrix.reindexStarAlgEquiv ℂ ℂ (jordanWignerOccupationEquiv n).symm (QM.ManyBody.cre j) =
      (2 : ℂ)⁻¹ • (majorana (Sum.inl j) - Complex.I • majorana (Sum.inr j)) := by
  constructor <;> ext u v
  · change QM.ManyBody.ann j (jordanWignerOccupationEquiv n u) (jordanWignerOccupationEquiv n v) = _
    rw [(jordanWigner_dirac_entries j u v).1, QM.ManyBody.ann_apply]
    simp only [mem_occupation, not_not, majorana_x_entry, stringSign_eq_jwSign]
    by_cases h : u j = 0
    · simp only [← occupation_flip_of_empty u j h, (jordanWignerOccupationEquiv n).apply_eq_iff_eq]
      by_cases hv : flip j u = v
      · subst v
        simp [flip_apply_self, h]
      · have hNe : v ≠ flip j u := fun heq => hv heq.symm
        simp [hv, hNe, h]
    · by_cases hv : flip j u = v
      · subst v
        have hbit : flip j u j = 0 := by
          rw [flip_apply_self]
          generalize u j = b at h ⊢
          fin_cases b <;> simp_all
        simp [h, hbit]
      · simp [hv, h]
  · change QM.ManyBody.cre j (jordanWignerOccupationEquiv n u) (jordanWignerOccupationEquiv n v) = _
    rw [(jordanWigner_dirac_entries j u v).2, QM.ManyBody.cre]
    simp only [mem_occupation, not_not, majorana_x_entry]
    by_cases h : v j = 0
    · simp only [← occupation_flip_of_empty v j h, (jordanWignerOccupationEquiv n).apply_eq_iff_eq]
      by_cases hu : u = flip j v
      · subst u
        simp only [h, true_and, if_true, Fermionic.flip_flip]
        rw [stringSign_flip, stringSign_eq_jwSign]
        simp
      · have hFlip : flip j u ≠ v := fun hv => hu (by rw [← hv, Fermionic.flip_flip])
        simp [h, hu, hFlip]
    · simp [h]

end Coelestis.ManyBody
