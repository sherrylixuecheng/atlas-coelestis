import Coelestis.MeanField.SpinContamination

namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix

/-- One doubly occupied spatial orbital has zero spin Casimir expectation. This also
witnesses the block hypotheses on a determinant with both spin sectors occupied. -/
example : uhfSpinSquaredExpectation (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) 0
    (slaterState 1 Finset.univ) = 0 := by
  let a : Fin 1 → Fin 2 := fun _ => 0
  let b : Fin 1 → Fin 2 := fun _ => 1
  let orbital : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
  have hu : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := one_mem _
  have hγ : rdm1 (slaterState 1 Finset.univ : Fock 2) = 1 := by
    rw [slaterState, rdm1_modeRotOp hu, rdm1_single]
    simp
  have ha : Function.Injective a := fun _ _ _ => Subsingleton.elim _ _
  have hb : Function.Injective b := fun _ _ _ => Subsingleton.elim _ _
  have hDisj : Disjoint (Set.range a) (Set.range b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    simp [a, b] at hj
  have hCover : ∀ k, k ∈ Set.range a ∪ Set.range b := by
    intro k; fin_cases k
    exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩]
  have h := uhf_spin_squared a b ha hb hDisj hCover hu Finset.univ orbital orbital
    (by intro i j; simp [hγ, a, orbital])
    (by intro i j; simp [hγ, b, orbital])
    (by intro i j; simp [hγ, a, b])
    (by intro i j; simp [hγ, a, b])
    (by intro x; simp [orbital])
    (by intro y; simp [orbital])
  simpa [a, b, orbital] using h

/-- Spin contamination: one alpha electron and one beta electron in orthogonal spatial
orbitals (alpha in orbital 0, beta in orbital 1) have `Nα = Nβ = 1`, `m = 0`, zero overlap,
and spin Casimir expectation `1`, the singlet-triplet mixture value. -/
example : uhfSpinSquaredExpectation (![0, 1] : Fin 2 → Fin 4) ![2, 3] 0
    (slaterState 1 {0, 3}) = 1 := by
  let a : Fin 2 → Fin 4 := ![0, 1]
  let b : Fin 2 → Fin 4 := ![2, 3]
  let A : Fin 1 → Fin 2 → ℂ := fun _ i => if i = 0 then 1 else 0
  let B : Fin 1 → Fin 2 → ℂ := fun _ i => if i = 1 then 1 else 0
  have hu : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ := one_mem _
  have hγ : rdm1 (slaterState 1 {0, 3} : Fock 4) =
      diagonal fun i => if i ∈ ({0, 3} : Finset (Fin 4)) then 1 else 0 := by
    rw [slaterState, rdm1_modeRotOp hu, rdm1_single]
    simp
  have ha : Function.Injective a := by decide
  have hb : Function.Injective b := by decide
  have hDisj : Disjoint (Set.range a) (Set.range b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    revert hj
    fin_cases i <;> fin_cases j <;> decide
  have hCover : ∀ k, k ∈ Set.range a ∪ Set.range b := by
    intro k; fin_cases k
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩]
  have h := uhf_spin_squared a b ha hb hDisj hCover hu {0, 3} A B
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hγ, a, A, diagonal])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hγ, b, B, diagonal])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hγ, a, b, diagonal])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hγ, a, b, diagonal])
    (by intro x; simp [A])
    (by intro y; simp [B])
  have hov : ∀ x y, (∑ i, (starRingEnd ℂ) (A x i) * B y i) = 0 := by
    intro x y; simp [A, B]
  simp only [hov, map_zero, Finset.sum_const_zero, Nat.cast_one, sub_self, zero_div,
    sub_zero] at h
  simpa [a, b] using h

end CoelestisTest.MeanField
