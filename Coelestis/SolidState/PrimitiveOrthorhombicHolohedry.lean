import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# SS-11 · Holohedry of the primitive orthorhombic lattice

For a primitive orthogonal basis with three strictly ordered positive
squared lengths, the integral Gram-preserving matrices are precisely
the diagonal sign changes. The shortest column has no component along
the two longer axes. Orthogonality removes its row from both other
columns, so the same argument applies in the remaining plane.
This computes one three-dimensional type. Centered lattices,
degenerate axis lengths and the exhaustive Bravais classification
are outside the theorem.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Gram product in an integral orthogonal lattice basis. -/
def orthorhombicGram (w : Fin 3 → ℝ) (x y : Fin 3 → ℤ) : ℝ :=
  ∑ i, w i * (x i : ℝ) * (y i : ℝ)

/-- Exact Gram stabilizer for distinct positive lengths in a primitive orthogonal cell. -/
theorem primitive_orthorhombic_gram_stabilizer (w : Fin 3 → ℝ)
    (h₀ : 0 < w 0) (h₀₁ : w 0 < w 1) (h₁₂ : w 1 < w 2)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (∀ i j, orthorhombicGram w (fun k => M k i) (fun k => M k j) =
        if i = j then w i else 0) ↔
      (∀ i j, i ≠ j → M i j = 0) ∧ (∀ i, M i i = 1 ∨ M i i = -1) := by
  have h₁ : 0 < w 1 := h₀.trans h₀₁
  have h₂ : 0 < w 2 := h₁.trans h₁₂
  have int_sq_bound (m : ℤ) (hm : m ≠ 0) : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hpos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    have hone : (1 : ℤ) ≤ m ^ 2 := by omega
    exact_mod_cast hone
  have sign_of_sq (m : ℤ) (hm : (m : ℝ) ^ 2 = 1) : m = 1 ∨ m = -1 := by
    have hz : m ^ 2 = (1 : ℤ) := by exact_mod_cast hm
    exact sq_eq_one_iff.mp hz
  have norm_term (i j : Fin 3) (hw : 0 < w i) :
      0 ≤ w i * (M i j : ℝ) ^ 2 := mul_nonneg hw.le (sq_nonneg _)
  have grows (i j : Fin 3) (hw : 0 < w i) (hm : M i j ≠ 0) :
      w i ≤ w i * (M i j : ℝ) ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (int_sq_bound _ hm) hw.le
  constructor
  · intro hg
    have hd (i : Fin 3) :
        w 0 * (M 0 i : ℝ) ^ 2 + w 1 * (M 1 i : ℝ) ^ 2 +
          w 2 * (M 2 i : ℝ) ^ 2 = w i := by
      simpa [orthorhombicGram, Fin.sum_univ_three, pow_two, mul_assoc] using hg i i
    have h10 : M 1 0 = 0 := by
      by_contra hn
      linarith [hd 0, grows 1 0 h₁ hn, norm_term 0 0 h₀, norm_term 2 0 h₂]
    have h20 : M 2 0 = 0 := by
      by_contra hn
      linarith [hd 0, grows 2 0 h₂ hn, norm_term 0 0 h₀, norm_term 1 0 h₁]
    have hs (i : Fin 3) (hi : w i * (M i i : ℝ) ^ 2 = w i) (hw : 0 < w i) :
        M i i = 1 ∨ M i i = -1 := by
      apply sign_of_sq
      apply mul_left_cancel₀ hw.ne'
      simpa only [mul_one] using hi
    have h00 : M 0 0 = 1 ∨ M 0 0 = -1 :=
      hs 0 (by simpa [h10, h20] using hd 0) h₀
    have row0 (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : M 0 j = 0 := by
      have H := hg 0 j
      simp only [orthorhombicGram, Fin.sum_univ_three, if_neg hj, h10, h20,
        Int.cast_zero, mul_zero, zero_mul, add_zero] at H
      have hsign : (M 0 0 : ℝ) ≠ 0 := by rcases h00 with he | he <;> norm_num [he]
      exact_mod_cast (mul_eq_zero.mp H).resolve_left (mul_ne_zero h₀.ne' hsign)
    have h01 := row0 1 (by decide)
    have h02 := row0 2 (by decide)
    have h21 : M 2 1 = 0 := by
      have H := hd 1
      simp [h01] at H
      by_contra hn
      linarith [grows 2 1 h₂ hn, norm_term 1 1 h₁]
    have h11 : M 1 1 = 1 ∨ M 1 1 = -1 :=
      hs 1 (by simpa [h01, h21] using hd 1) h₁
    have h12 : M 1 2 = 0 := by
      have H := hg 1 2
      simp only [orthorhombicGram, Fin.sum_univ_three,
        if_neg (show (1 : Fin 3) ≠ 2 by decide), h01, h21,
        Int.cast_zero, mul_zero, zero_mul, zero_add, add_zero] at H
      have hsign : (M 1 1 : ℝ) ≠ 0 := by rcases h11 with he | he <;> norm_num [he]
      exact_mod_cast (mul_eq_zero.mp H).resolve_left (mul_ne_zero h₁.ne' hsign)
    have h22 : M 2 2 = 1 ∨ M 2 2 = -1 :=
      hs 2 (by simpa [h02, h12] using hd 2) h₂
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | contradiction | assumption
    · intro i
      fin_cases i <;> assumption
  · rintro ⟨hoff, hdiag⟩ i j
    rcases hdiag 0 with h0 | h0 <;> rcases hdiag 1 with h1 | h1 <;>
      rcases hdiag 2 with h2 | h2 <;> fin_cases i <;> fin_cases j <;>
      norm_num [orthorhombicGram, Fin.sum_univ_three, h0, h1, h2,
        hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
        hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide)]

end Coelestis.SolidState
