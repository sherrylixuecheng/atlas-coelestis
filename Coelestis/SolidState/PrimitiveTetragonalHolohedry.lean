import Coelestis.SolidState.PrimitiveOrthorhombicHolohedry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# SS-11 · Integral Gram isometries of a primitive tetragonal lattice

The primitive basis has Gram diagonal `(A, A, C)`, where `A` and `C` are
the positive squared basal and axial lengths. Assume `A ≠ C`, allowing
both axial aspect ratios. If the axial direction is longer, the two
shortest basis columns cannot acquire axial components. If it is shorter,
the axial basis column must be a signed axial vector, and orthogonality
again separates the basal plane. The remaining integral unit columns are
signed basal basis vectors with distinct axes.

The stabilizer consists of the optional basal swap and three independent
signs, so every stabilizer matrix is unimodular and there are sixteen.
These are statements about the primitive integral basis and concern
neither centered tetragonal cells nor exhaustive Bravais classification.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Integer sign encoded by one Boolean. -/
def tetragonalAxisSign (b : Bool) : ℤ := if b then -1 else 1

/-- Optional interchange of the basal axes and independent column signs. -/
def primitiveTetragonalMatrix (p : Bool × (Fin 3 → Bool)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  if p.1 then
    !![0, tetragonalAxisSign (p.2 1), 0;
      tetragonalAxisSign (p.2 0), 0, 0; 0, 0, tetragonalAxisSign (p.2 2)]
  else
    !![tetragonalAxisSign (p.2 0), 0, 0;
      0, tetragonalAxisSign (p.2 1), 0; 0, 0, tetragonalAxisSign (p.2 2)]

/-- Column Gram equations in the primitive tetragonal integral basis. -/
def primitiveTetragonalPreservesGram (A C : ℝ) (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ i j, orthorhombicGram ![A, A, C] (fun k => M k i) (fun k => M k j) =
    if i = j then (![A, A, C] : Fin 3 → ℝ) i else 0

private theorem tetragonal_sign_nonzero (b : Bool) : tetragonalAxisSign b ≠ 0 := by
  cases b <;> decide

private theorem tetragonal_sign_sq_int (b : Bool) : tetragonalAxisSign b * tetragonalAxisSign b = 1 := by
  cases b <;> decide

private theorem tetragonal_sign_sq_real (b : Bool) :
    (tetragonalAxisSign b : ℝ) * (tetragonalAxisSign b : ℝ) = 1 := by
  exact_mod_cast tetragonal_sign_sq_int b

private theorem tetragonal_sign_injective : Function.Injective tetragonalAxisSign := by
  intro b c h
  cases b <;> cases c <;> simp_all [tetragonalAxisSign]

private theorem int_square_lower (m : ℤ) (hm : m ≠ 0) : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
  have hpos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  exact_mod_cast (show (1 : ℤ) ≤ m ^ 2 by omega)

private theorem int_square_unit_sign (m : ℤ) (hm : (m : ℝ) ^ 2 = 1) :
    ∃ b : Bool, m = tetragonalAxisSign b := by
  have hs : m ^ 2 = (1 : ℤ) := by exact_mod_cast hm
  rcases sq_eq_one_iff.mp hs with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem tetragonal_basal_unit (x y : ℤ) (h : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = 1) :
    ((x : ℝ) ^ 2 = 1 ∧ y = 0) ∨ (x = 0 ∧ (y : ℝ) ^ 2 = 1) := by
  by_cases hx : x = 0
  · exact Or.inr ⟨hx, by simpa [hx] using h⟩
  · have hy : y = 0 := by
      by_contra hy
      linarith [int_square_lower x hx, int_square_lower y hy]
    exact Or.inl ⟨by simpa [hy] using h, hy⟩

private theorem tetragonal_matrix_preserves (A C : ℝ) (p : Bool × (Fin 3 → Bool)) :
    primitiveTetragonalPreservesGram A C (primitiveTetragonalMatrix p) := by
  rcases p with ⟨swap, s⟩
  intro i j
  cases swap <;> fin_cases i <;> fin_cases j <;>
    norm_num [primitiveTetragonalMatrix, orthorhombicGram, Fin.sum_univ_three, mul_assoc,
      tetragonal_sign_sq_real]

private theorem tetragonal_matrix_transpose_mul_self (p : Bool × (Fin 3 → Bool)) :
    (primitiveTetragonalMatrix p).transpose * primitiveTetragonalMatrix p = 1 := by
  rcases p with ⟨swap, s⟩
  cases swap <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [primitiveTetragonalMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply, tetragonal_sign_sq_int]

private theorem tetragonal_matrix_injective : Function.Injective primitiveTetragonalMatrix := by
  rintro ⟨swap, s⟩ ⟨swap', t⟩ h
  have he (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) h
  cases swap <;> cases swap'
  · congr 1
    funext i
    apply tetragonal_sign_injective
    fin_cases i
    · simpa [primitiveTetragonalMatrix] using he 0 0
    · simpa [primitiveTetragonalMatrix] using he 1 1
    · simpa [primitiveTetragonalMatrix] using he 2 2
  · exact False.elim (tetragonal_sign_nonzero (s 0) (by
      simpa [primitiveTetragonalMatrix] using he 0 0))
  · exact False.elim (tetragonal_sign_nonzero (t 0) (by
      simpa [primitiveTetragonalMatrix] using (he 0 0).symm))
  · congr 1
    funext i
    apply tetragonal_sign_injective
    fin_cases i
    · simpa [primitiveTetragonalMatrix] using he 1 0
    · simpa [primitiveTetragonalMatrix] using he 0 1
    · simpa [primitiveTetragonalMatrix] using he 2 2

/-- Exact stabilizer for both choices of the shorter direction. -/
theorem primitive_tetragonal_gram_stabilizer (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    primitiveTetragonalPreservesGram A C M ↔
      ∃ p : Bool × (Fin 3 → Bool), M = primitiveTetragonalMatrix p := by
  refine ⟨fun hg => ?_, fun ⟨p, hp⟩ => hp ▸ tetragonal_matrix_preserves A C p⟩
  have hDiag (i : Fin 3) :
      A * (M 0 i : ℝ) ^ 2 + A * (M 1 i : ℝ) ^ 2 + C * (M 2 i : ℝ) ^ 2 =
        (![A, A, C] : Fin 3 → ℝ) i := by
    simpa [orthorhombicGram, Fin.sum_univ_three, pow_two, mul_assoc] using hg i i
  have hOff (i j : Fin 3) (hij : i ≠ j) :
      A * (M 0 i : ℝ) * (M 0 j : ℝ) + A * (M 1 i : ℝ) * (M 1 j : ℝ) +
        C * (M 2 i : ℝ) * (M 2 j : ℝ) = 0 := by
    simpa [orthorhombicGram, Fin.sum_univ_three, hij] using hg i j
  have hWeighted (w : ℝ) (hw : 0 < w) (m : ℤ) (hm : m ≠ 0) :
      w ≤ w * (m : ℝ) ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (int_square_lower m hm) hw.le
  have hCancel {w : ℝ} {x y : ℤ} (hw : 0 < w) (hx : x ≠ 0)
      (hxy : w * (x : ℝ) * (y : ℝ) = 0) : y = 0 := by
    have hxn : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    exact_mod_cast (mul_eq_zero.mp hxy).resolve_left (mul_ne_zero hw.ne' hxn)
  have hBasalAxial (i : Fin 3) (hi : i = 0 ∨ i = 1) : M 2 i = 0 := by
    rcases lt_or_gt_of_ne hAC with hLong | hShort
    · have hd : A * (M 0 i : ℝ) ^ 2 + A * (M 1 i : ℝ) ^ 2 + C * (M 2 i : ℝ) ^ 2 = A := by
        have h := hDiag i
        rcases hi with rfl | rfl <;> simpa using h
      by_contra hm
      linarith [hWeighted C hC _ hm, mul_nonneg hA.le (sq_nonneg (M 0 i : ℝ)),
        mul_nonneg hA.le (sq_nonneg (M 1 i : ℝ))]
    · have hd : A * (M 0 2 : ℝ) ^ 2 + A * (M 1 2 : ℝ) ^ 2 + C * (M 2 2 : ℝ) ^ 2 = C := by
        simpa using hDiag 2
      have h02 : M 0 2 = 0 := by
        by_contra hm
        linarith [hWeighted A hA _ hm, mul_nonneg hA.le (sq_nonneg (M 1 2 : ℝ)),
          mul_nonneg hC.le (sq_nonneg (M 2 2 : ℝ))]
      have h12 : M 1 2 = 0 := by
        by_contra hm
        linarith [hWeighted A hA _ hm, mul_nonneg hA.le (sq_nonneg (M 0 2 : ℝ)),
          mul_nonneg hC.le (sq_nonneg (M 2 2 : ℝ))]
      have h22 : M 2 2 ≠ 0 := by
        intro hm
        have hz : (0 : ℝ) = C := by simpa [h02, h12, hm] using hd
        exact hC.ne' hz.symm
      have h2i : (2 : Fin 3) ≠ i := by rcases hi with rfl | rfl <;> decide
      exact hCancel hC h22 (by simpa [h02, h12] using hOff 2 i h2i)
  have h20 := hBasalAxial 0 (Or.inl rfl)
  have h21 := hBasalAxial 1 (Or.inr rfl)
  have hBasalSq (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      (M 0 i : ℝ) ^ 2 + (M 1 i : ℝ) ^ 2 = 1 := by
    have h := hDiag i
    have hw : (![A, A, C] : Fin 3 → ℝ) i = A := by rcases hi with rfl | rfl <;> rfl
    rw [hw, hBasalAxial i hi] at h
    apply mul_left_cancel₀ hA.ne'
    simpa [mul_add] using h
  have hAxisSq (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) : (M 2 2 : ℝ) ^ 2 = 1 := by
    apply mul_left_cancel₀ hC.ne'
    simpa [h02, h12] using hDiag 2
  rcases tetragonal_basal_unit (M 0 0) (M 1 0) (hBasalSq 0 (Or.inl rfl)) with
    ⟨h00sq, h10⟩ | ⟨h00, h10sq⟩
  · obtain ⟨s0, h00⟩ := int_square_unit_sign _ h00sq
    have h0j (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : M 0 j = 0 :=
      hCancel hA (h00 ▸ tetragonal_sign_nonzero s0) (by simpa [h10, h20] using hOff 0 j hj)
    have h01 := h0j 1 (by decide)
    have h02 := h0j 2 (by decide)
    obtain ⟨s1, h11⟩ := int_square_unit_sign _
      (by simpa [h01] using hBasalSq 1 (Or.inr rfl))
    have h12 : M 1 2 = 0 := hCancel hA (h11 ▸ tetragonal_sign_nonzero s1)
      (by simpa [h01, h21] using hOff 1 2 (by decide))
    obtain ⟨s2, h22⟩ := int_square_unit_sign _ (hAxisSq h02 h12)
    refine ⟨(false, ![s0, s1, s2]), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [primitiveTetragonalMatrix, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · obtain ⟨s0, h10⟩ := int_square_unit_sign _ h10sq
    have h1j (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : M 1 j = 0 :=
      hCancel hA (h10 ▸ tetragonal_sign_nonzero s0) (by simpa [h00, h20] using hOff 0 j hj)
    have h11 := h1j 1 (by decide)
    have h12 := h1j 2 (by decide)
    obtain ⟨s1, h01⟩ := int_square_unit_sign _
      (by simpa [h11] using hBasalSq 1 (Or.inr rfl))
    have h02 : M 0 2 = 0 := hCancel hA (h01 ▸ tetragonal_sign_nonzero s1)
      (by simpa [h11, h21] using hOff 1 2 (by decide))
    obtain ⟨s2, h22⟩ := int_square_unit_sign _ (hAxisSq h02 h12)
    refine ⟨(true, ![s0, s1, s2]), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [primitiveTetragonalMatrix, h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Gram-preserving integer matrices act invertibly on the integral lattice. -/
theorem primitive_tetragonal_gram_unimodular (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM : primitiveTetragonalPreservesGram A C M) :
    IsUnit M.det := by
  obtain ⟨p, rfl⟩ := (primitive_tetragonal_gram_stabilizer A C hA hC hAC M).mp hM
  have h := congrArg Matrix.det (tetragonal_matrix_transpose_mul_self p)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- The primitive tetragonal integral Gram stabilizer has order sixteen. -/
theorem primitive_tetragonal_gram_stabilizer_card (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // primitiveTetragonalPreservesGram A C M} = 16 := by
  let f (p : Bool × (Fin 3 → Bool)) :
      {M : Matrix (Fin 3) (Fin 3) ℤ // primitiveTetragonalPreservesGram A C M} :=
    ⟨primitiveTetragonalMatrix p, tetragonal_matrix_preserves A C p⟩
  have hInj : Function.Injective f := fun _ _ h =>
    tetragonal_matrix_injective (congrArg Subtype.val h)
  have hSurj : Function.Surjective f := by
    intro M
    obtain ⟨p, hp⟩ := (primitive_tetragonal_gram_stabilizer A C hA hC hAC M.val).mp M.property
    exact ⟨p, Subtype.ext hp.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hInj, hSurj⟩), Nat.card_eq_fintype_card]
  simp

end Coelestis.SolidState
