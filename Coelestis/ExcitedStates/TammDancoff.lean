import Coelestis.ExcitedStates.ConfigurationInteractionSingles

/-!
# ES-10 · Finite TDHF Tamm–Dancoff approximation

Use a finite orthonormal determinant basis and the occupied-to-virtual excitation operators of
one reference determinant. The resonant TDHF block is evaluated in the double-commutator form.
The phase of each excitation is chosen to produce the corresponding determinant in the CIS
basis. Dropping the coupling block and setting the backward amplitudes to zero gives the
forward eigenproblem. The resonant matrix is the CIS matrix shifted by the reference energy.
The physical interpretation uses orthonormal orbitals and a stationary Hartree–Fock reference,
but the algebraic Lean identity below assumes neither a unitary orbital matrix nor stationarity.
The block equations are inputs to this formulation, with no derivation of the time-dependent
Hartree–Fock linearization or bound for replacing its coupling block by zero.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Matrix QM.ManyBody

/-- Phase of the orbital substitution `i → a` on the reference determinant. -/
noncomputable def tdaPhase {K : ℕ} (R : Finset (Fin K)) (i a : Fin K) : ℂ :=
  jwSign a (R.erase i) * jwSign i (R.erase i)

/-- A phase-fixed particle–hole excitation on the reference's particle-number sector. -/
noncomputable def tdaExcitation {K : ℕ} {R : Finset (Fin K)} (S : SingleConfiguration R) :
    Matrix (Conf K R.card) (Conf K R.card) ℂ :=
  let i := S.2.choose
  let a := S.2.choose_spec.2.choose
  tdaPhase R i a • (cre a * ann i).submatrix Subtype.val Subtype.val

/-- Resonant double-commutator matrix in the singles basis. Its `S,T` entry is the
reference expectation of `[E_S†, [H, E_T]]`. -/
noncomputable def tdhfResonantBlock {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (SingleConfiguration R) (SingleConfiguration R) ℂ :=
  let r : Conf K R.card := ⟨R, rfl⟩
  let M := Correlation.fciMatrix R.card u H
  Matrix.of fun S T =>
    let E := tdaExcitation T
    let D := (tdaExcitation S)ᴴ
    (D * (M * E - E * M) - (M * E - E * M) * D) r r

/-- The excitation-energy form of CIS, with the reference determinant energy subtracted. -/
noncomputable def cisExcitationMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (SingleConfiguration R) (SingleConfiguration R) ℂ :=
  cisMatrix R u H - referenceEnergy R u H • 1

private theorem tdaPhase_sq {K : ℕ} (R : Finset (Fin K)) (i a : Fin K) :
    tdaPhase R i a * tdaPhase R i a = 1 := by
  unfold tdaPhase
  calc
    _ = (jwSign a (R.erase i) * jwSign a (R.erase i)) *
        (jwSign i (R.erase i) * jwSign i (R.erase i)) := by ring
    _ = 1 := by rw [jwSign_mul_self, jwSign_mul_self, one_mul]

private theorem tdaExcitation_apply {K : ℕ} {R : Finset (Fin K)}
    (S : SingleConfiguration R) (P Q : Conf K R.card) :
    tdaExcitation S P Q =
      let i := S.2.choose
      let a := S.2.choose_spec.2.choose
      if i ∈ Q.1 ∧ a ∉ Q.1.erase i ∧ P.1 = insert a (Q.1.erase i) then
        tdaPhase R i a * tdaPhase Q.1 i a else 0 := by
  simp only [tdaExcitation, Matrix.smul_apply, Matrix.submatrix_apply, hop_apply, mul_ite,
    mul_zero, smul_eq_mul, tdaPhase]

private theorem tdaExcitation_reference_column {K : ℕ} {R : Finset (Fin K)}
    (S : SingleConfiguration R) (P : Conf K R.card) :
    tdaExcitation S P ⟨R, rfl⟩ = if P = S.1 then 1 else 0 := by
  rw [tdaExcitation_apply]
  dsimp only
  have ⟨hi, hAS⟩ := S.2.choose_spec
  have ⟨ha, hS⟩ := hAS.choose_spec
  have haErase : hAS.choose ∉ R.erase S.2.choose :=
    fun h => ha (Finset.mem_of_mem_erase h)
  simp only [hi, haErase, not_false_eq_true, true_and, ← hS, Subtype.val_inj, tdaPhase_sq]

private theorem tdaExcitation_reference_row {K : ℕ} {R : Finset (Fin K)}
    (S : SingleConfiguration R) (Q : Conf K R.card) :
    tdaExcitation S ⟨R, rfl⟩ Q = 0 := by
  rw [tdaExcitation_apply]
  dsimp only
  have ha := S.2.choose_spec.2.choose_spec.1
  apply ite_eq_right
  intro h
  apply ha
  let a := S.2.choose_spec.2.choose
  exact Eq.mpr (congrArg (fun s : Finset (Fin K) => a ∈ s) h.2.2)
    (Finset.mem_insert_self _ _)

private theorem tdaExcitation_single_row {K : ℕ} {R : Finset (Fin K)}
    (S T : SingleConfiguration R) (Q : Conf K R.card) :
    tdaExcitation T S.1 Q = if S = T ∧ Q = ⟨R, rfl⟩ then 1 else 0 := by
  by_cases hQ : Q = ⟨R, rfl⟩
  · subst Q
    simp [tdaExcitation_reference_column, Subtype.val_inj]
  rw [ite_eq_right (fun h => hQ h.2), tdaExcitation_apply]
  dsimp only
  apply ite_eq_right
  rintro ⟨hiQ, haQ, hSQ⟩
  let i := T.2.choose
  let a := T.2.choose_spec.2.choose
  have hi := T.2.choose_spec.1
  have ⟨ha, _⟩ := T.2.choose_spec.2.choose_spec
  obtain ⟨j, hj, b, hb, hS⟩ := S.2
  change i ∈ Q.1 at hiQ
  change a ∉ Q.1.erase i at haQ
  change S.1.1 = insert a (Q.1.erase i) at hSQ
  change i ∈ R at hi
  change a ∉ R at ha
  have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
  have hba : a = b := by
    have haS : a ∈ S.1.1 := hSQ.symm ▸ Finset.mem_insert_self _ _
    rw [hS, Finset.mem_insert] at haS
    exact haS.resolve_right (fun h => ha (Finset.mem_of_mem_erase h))
  have hij : i = j := by
    have hiS : i ∉ S.1.1 := by
      rw [hSQ, Finset.mem_insert, Finset.mem_erase]
      simp [Ne.symm hai]
    by_contra hn
    apply hiS
    rw [hS]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, hi⟩)
  have hErase : Q.1.erase i = R.erase i := by
    have hInsert : insert a (Q.1.erase i) = insert a (R.erase i) := by
      calc
        _ = S.1.1 := hSQ.symm
        _ = _ := by rw [hS, hba, hij]
    have haR : a ∉ R.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    simpa only [Finset.erase_insert haQ, Finset.erase_insert haR] using
      congrArg (fun s : Finset (Fin K) => s.erase a) hInsert
  apply hQ
  apply Subtype.ext
  calc
    Q.1 = insert i (Q.1.erase i) := (Finset.insert_erase hiQ).symm
    _ = R := by rw [hErase, Finset.insert_erase hi]

/-- **ES-10.1.** In the zero-coupling RPA matrix, forward vectors `(X,0)` solve the
full block equation exactly when they solve the resonant equation. -/
theorem tammDancoff_forward_iff {m : Type*} [Fintype m] (A : Matrix m m ℂ)
    (X : m → ℂ) (ω : ℂ) :
    fromBlocks A 0 0 (-(A.map star)) *ᵥ Sum.elim X (0 : m → ℂ) =
        ω • Sum.elim X (0 : m → ℂ) ↔ A *ᵥ X = ω • X := by
  rw [fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero]
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · intro h
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => simp

/-- **ES-10.2.** The resonant TDHF matrix is the CIS Hamiltonian shifted by the
reference energy. This algebraic identity has the physical TDHF interpretation for a stationary
Hartree–Fock reference; stationarity is not a premise of this theorem. -/
theorem tdhfResonantBlock_eq_cisExcitationMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    tdhfResonantBlock R u H = cisExcitationMatrix R u H := by
  classical
  ext S T
  let r : Conf K R.card := ⟨R, rfl⟩
  let M := Correlation.fciMatrix R.card u H
  let E := tdaExcitation T
  let D := (tdaExcitation S)ᴴ
  change (D * (M * E - E * M) - (M * E - E * M) * D) r r =
    (cisExcitationMatrix R u H) S T
  have hLeft (Q : Conf K R.card) : D r Q = if Q = S.1 then 1 else 0 := by
    simp [D, r, tdaExcitation_reference_column, apply_ite star]
  have hRight (Q : Conf K R.card) : D Q r = 0 := by
    simp [D, r, tdaExcitation_reference_row]
  have hME : (M * E) S.1 r = M S.1 T.1 := by
    simp [Matrix.mul_apply, E, r, tdaExcitation_reference_column, mul_ite]
  have hEM : (E * M) S.1 r = if S = T then M r r else 0 := by
    by_cases hST : S = T <;>
      simp [Matrix.mul_apply, E, tdaExcitation_single_row, hST, ite_mul, r]
  rw [Matrix.sub_apply]
  simp only [Matrix.mul_apply, hLeft, hRight, ite_mul, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, sub_zero]
  rw [Matrix.sub_apply, hME, hEM]
  by_cases hST : S = T <;>
    simp [cisExcitationMatrix, cisMatrix, referenceEnergy, M, r, hST]

/-- **ES-10.3.** A Hermitian Hamiltonian gives a Hermitian resonant problem. -/
theorem tdhfResonantBlock_isHermitian {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) {H : FockOp K} (hH : H.IsHermitian) :
    (tdhfResonantBlock R u H).IsHermitian := by
  rw [tdhfResonantBlock_eq_cisExcitationMatrix]
  have hM := Correlation.fciMatrix_isHermitian (u := u) (N := R.card) hH
  exact (hM.submatrix Subtype.val).sub
    (isHermitian_one.smul (hM.apply ⟨R, rfl⟩ ⟨R, rfl⟩))

end Coelestis.ExcitedStates
