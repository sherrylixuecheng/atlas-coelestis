import Mathlib

/-!
# MB-19 · Singular two-mode fermionic Bloch–Messiah decomposition

For two modes the CAR make V Uᵀ skew. Its determinant vanishes when U is
singular, so it is zero. Normalize a nonzero row of U to choose an input
unitary D. Then U D† and V Dᵀ have complementary column supports and sum
to an output unitary. If U vanishes both slots are holes. This complements
the invertible case MB-20 and makes no assertion for more than two modes.
-/

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
namespace Coelestis.ManyBody

/-- A singular normal block forces the mixed contraction to vanish in dimension two. -/
theorem blochMessiah_twoMode_mixed_zero (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : U.det = 0) (hPair : U * Vᵀ + V * Uᵀ = 0) :
    V * Uᵀ = 0 := by
  let K := V * Uᵀ
  have hskew : Kᵀ + K = 0 := by simpa only [K, transpose_mul, transpose_transpose] using hPair
  have e (i j : Fin 2) : K j i + K i j = 0 :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j) hskew
  have h00 : K 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * e 0 0
  have h11 : K 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * e 1 1
  have h10 : K 1 0 = -K 0 1 := by linear_combination e 0 1
  have hd : K.det = 0 := by rw [show K = V * Uᵀ from rfl, det_mul, det_transpose, hdet, mul_zero]
  rw [det_fin_two, h00, h11, h10] at hd
  have h01 : K 0 1 = 0 := by
    have hsq : K 0 1 * K 0 1 = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hsq).elim id id
  change K = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, h01]

private lemma row_basis (a b : ℂ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : ℂ,
      let D := t • (!![a, b; -conj b, conj a] : Matrix (Fin 2) (Fin 2) ℂ)
      D * Dᴴ = 1 := by
  let c := Real.sqrt (Complex.normSq a + Complex.normSq b)
  have hpos : 0 < Complex.normSq a + Complex.normSq b := by
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb)
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hc2 : (c : ℂ) * c = Complex.normSq a + (Complex.normSq b : ℂ) := by
    exact_mod_cast (show c * c = Complex.normSq a + Complex.normSq b by
      rw [← pow_two]; exact Real.sq_sqrt hpos.le)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -conj b, conj a]
  have hA : A * Aᴴ = ((c : ℂ) * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hc2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, Complex.mul_conj,
        mul_comm (conj b) b, mul_comm (conj a) a] <;> ring
  refine ⟨(c : ℂ)⁻¹, ?_⟩
  change ((c : ℂ)⁻¹ • A) * ((c : ℂ)⁻¹ • A)ᴴ = 1
  rw [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, hA, mul_smul,
    inv_smul_smul₀ hc, inv_smul_smul₀ hc]

/-- With complementary real diagonal blocks P and I-P the right-hand factors
are D on annihilators and its entrywise conjugate on creators. -/
theorem blochMessiah_twoMode_of_singular (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : U.det = 0) (hNormal : U * Uᴴ + V * Vᴴ = 1)
    (hPair : U * Vᵀ + V * Uᵀ = 0) :
    ∃ C D P : Matrix (Fin 2) (Fin 2) ℂ,
      C * Cᴴ = 1 ∧ D * Dᴴ = 1 ∧ (P = 0 ∨ P = !![1, 0; 0, 0]) ∧
      U = C * P * D ∧ V = C * (1 - P) * Dᴴᵀ := by
  by_cases hu : U = 0
  · subst U
    refine ⟨V, 1, 0, ?_, by simp, Or.inl rfl, by simp, by simp⟩
    simpa using hNormal
  have hrow : ∃ i, U i 0 ≠ 0 ∨ U i 1 ≠ 0 := by
    by_contra! h
    apply hu
    ext i j
    fin_cases j
    · exact (h i).1
    · exact (h i).2
  obtain ⟨i, hi⟩ := hrow
  obtain ⟨t, ht⟩ := row_basis _ _ hi
  let D : Matrix (Fin 2) (Fin 2) ℂ := t • !![U i 0, U i 1; -conj (U i 1), conj (U i 0)]
  have hD : D * Dᴴ = 1 := ht
  have hDi : Dᴴ * D = 1 := mul_eq_one_comm.mp hD
  have hDt : Dᵀ * Dᴴᵀ = 1 := by rw [← transpose_mul, hDi, transpose_one]
  let A := U * Dᴴ
  let B := V * Dᵀ
  have hA (j : Fin 2) : A j 1 = 0 := by
    have hminor : U j 1 * U i 0 - U j 0 * U i 1 = 0 := by
      rw [det_fin_two] at hdet
      fin_cases i <;> fin_cases j
      · ring
      · change U 1 1 * U 0 0 - U 1 0 * U 0 1 = 0
        linear_combination hdet
      · change U 0 1 * U 1 0 - U 0 0 * U 1 1 = 0
        linear_combination -hdet
      · ring
    simp [A, D, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def]
    linear_combination conj t * hminor
  have hB (j : Fin 2) : B j 0 = 0 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j i)
      (blochMessiah_twoMode_mixed_zero U V hdet hPair)
    simp [Matrix.mul_apply, Fin.sum_univ_two] at he
    simp [B, D, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination t * he
  have hAB : A * Bᴴ = 0 := by
    ext j k
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  have hBA : B * Aᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hAB
  have hC : (A + B) * (A + B)ᴴ = 1 := by
    rw [conjTranspose_add, add_mul, mul_add, mul_add, hAB, hBA, add_zero, zero_add]
    have ha : A * Aᴴ = U * Uᴴ := by
      unfold A
      rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc Dᴴ, hDi, one_mul]
    have hb : B * Bᴴ = V * Vᴴ := by
      unfold B
      rw [conjTranspose_mul, conjTranspose_transpose_eq_transpose_conjTranspose,
        mul_assoc, ← mul_assoc Dᵀ, hDt, one_mul]
    rw [ha, hb, hNormal]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hP : (A + B) * P = A := by
    ext j k
    fin_cases k <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  have hQ : (A + B) * (1 - P) = B := by rw [mul_sub, mul_one, hP, add_sub_cancel_left]
  refine ⟨A + B, D, P, hC, hD, Or.inr rfl, ?_, ?_⟩
  · rw [hP, show A = U * Dᴴ from rfl, mul_assoc, hDi, mul_one]
  · rw [hQ, show B = V * Dᵀ from rfl, mul_assoc, hDt, mul_one]

end Coelestis.ManyBody
