import Coelestis.SolidState.CrystallographicPointGroups
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.AlgebraicCard
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SS-52 · Integral Gram stabilizer for a rationally independent triclinic Gram form

The diagonal entries are the first three coefficients and the symmetric
off-diagonal entries are the other three. If all six are linearly
independent over the rationals, an integral Gram isometry must preserve
each of the six elementary symmetric matrices. The diagonal forms force
independent axis signs and the off-diagonal forms force the signs to
agree. The stabilizer is exactly the identity and inversion.

This sufficient condition has positive-definite witnesses. For any
transcendental real number between zero and one quarter, use its first
six powers as coefficients. The field assumption concerns independence
of these six real numbers, not independence of lattice vectors. The
result does not classify all triclinic forms. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix
open MeasureTheory Set

namespace Coelestis.SolidState

/-- The symmetric matrix with coefficients ordered as 00, 11, 22, 01, 02, 12. -/
def triclinicGram {R : Type*} (g : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![g 0, g 3, g 4; g 3, g 1, g 5; g 4, g 5, g 2]

private abbrev TriclinicMatrix := Matrix (Fin 3) (Fin 3) ℤ

private def triclinicBasisGram (k : Fin 6) : TriclinicMatrix :=
  triclinicGram (Pi.single k 1)

private theorem triclinic_gram_expansion (g : Fin 6 → ℝ) :
    triclinicGram g = ∑ k, g k • cpgCast (triclinicBasisGram k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triclinicGram, triclinicBasisGram, cpgCast_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.single_apply, Fin.sum_univ_succ]

private theorem triclinic_basis_gram_preserved (g : Fin 6 → ℝ) (hg : LinearIndependent ℚ g)
    (M : TriclinicMatrix) (h : (cpgCast M)ᵀ * triclinicGram g * cpgCast M = triclinicGram g)
    (k : Fin 6) : Mᵀ * triclinicBasisGram k * M = triclinicBasisGram k := by
  let E := triclinicBasisGram
  have hL : (cpgCast M)ᵀ * triclinicGram g * cpgCast M =
      ∑ i, g i • cpgCast (Mᵀ * E i * M) := by
    rw [triclinic_gram_expansion g, Finset.mul_sum, Finset.sum_mul]
    simp only [map_mul, cpgCast_transpose, Matrix.mul_smul, Matrix.smul_mul, E]
  have hZero : (∑ i, g i • cpgCast (Mᵀ * E i * M - E i)) = 0 := by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, ← hL,
      show (∑ i, g i • cpgCast (E i)) = triclinicGram g from (triclinic_gram_expansion g).symm,
      h, sub_self]
  apply sub_eq_zero.mp
  ext r c
  let b (i : Fin 6) : ℚ := (Mᵀ * E i * M - E i) r c
  have hz : ∑ i, b i • g i = 0 := by
    have hEntry := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A r c) hZero
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, cpgCast_apply, smul_eq_mul,
      Rat.smul_def, Rat.cast_intCast, mul_comm, b] using hEntry
  have hk := Fintype.linearIndependent_iff.mp hg b hz k
  change (((Mᵀ * E k * M - E k) r c : ℤ) : ℚ) = 0 at hk
  exact_mod_cast hk

private theorem triclinic_gram_diagonal_constraints (M : TriclinicMatrix)
    (h : ∀ k, Mᵀ * triclinicBasisGram k * M = triclinicBasisGram k) (r c : Fin 3) :
    M r c * M r c = if r = c then 1 else 0 := by
  let k : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) r
  have he := congrArg (fun A : TriclinicMatrix => A c c) (h k)
  fin_cases r <;> fin_cases c <;>
    simpa [k, triclinicBasisGram, triclinicGram, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.single_apply, Fin.sum_univ_three] using he

private theorem triclinic_small_transcendental :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧ Transcendental ℚ t := by
  by_contra! h
  have hSub : Ioo (0 : ℝ) (1 / 4) ⊆ {t : ℝ | IsAlgebraic ℚ t} := by
    intro t ht
    exact not_not.mp (h t ht.1 ht.2)
  have hNull := (Algebraic.countable ℚ ℝ).measure_zero volume
  have hEq : volume (Ioo (0 : ℝ) (1 / 4)) = 0 :=
    le_antisymm ((measure_mono hSub).trans_eq hNull) bot_le
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hEq
  norm_num at hEq

private theorem triclinic_powers_independent {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (fun i : Fin 6 => t ^ (i : ℕ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  let p : Polynomial ℚ := ∑ j : Fin 6, Polynomial.monomial (j : ℕ) (a j)
  have hEval : Polynomial.aeval t p = 0 := by
    simpa only [p, map_sum, Polynomial.aeval_monomial, Algebra.smul_def] using h
  have hP : p = 0 := transcendental_iff.mp ht p hEval
  have hCoeff : p.coeff (i : ℕ) = a i := by
    dsimp [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ (fun he => hj (Fin.ext he.symm))
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  rw [hP, Polynomial.coeff_zero] at hCoeff
  exact hCoeff.symm

private theorem triclinic_witness_positive {t : ℝ} (ht : 0 < t) (htSmall : t < 1 / 4) :
    (triclinicGram (fun i : Fin 6 => t ^ (i : ℕ))).PosDef := by
  have ht1 : t ≤ 1 := by linarith
  have hPow {m n : ℕ} (hmn : m ≤ n) : t ^ n ≤ t ^ m :=
    pow_le_pow_of_le_one ht.le ht1 hmn
  have hCross (a x y : ℝ) (ha : 0 ≤ a) (haMax : a ≤ t ^ 3) :
      -(t ^ 3 * (x ^ 2 + y ^ 2)) ≤ 2 * a * x * y := by
    have haBound := mul_le_mul_of_nonneg_right haMax (add_nonneg (sq_nonneg x) (sq_nonneg y))
    nlinarith only [haBound, mul_nonneg ha (sq_nonneg (x + y))]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change (triclinicGram (fun i : Fin 6 => t ^ (i : ℕ)))ᴴ =
      triclinicGram (fun i : Fin 6 => t ^ (i : ℕ))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triclinicGram, Matrix.conjTranspose_apply]
  · intro v hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    have hV : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      have hSum : 0 < ∑ j : Fin 3, v j ^ 2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg (v j))
          ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      simpa only [Fin.sum_univ_three] using hSum
    have hD : 0 < t ^ 2 - 2 * t ^ 3 := by
      nlinarith only [mul_pos (sq_pos_of_pos ht) (show 0 < 1 - 2 * t by linarith)]
    have hD0 : t ^ 2 ≤ 1 := by simpa using hPow (show 0 ≤ 2 by decide)
    have hD1 : t ^ 2 ≤ t := by simpa using hPow (show 1 ≤ 2 by decide)
    have d0 := mul_le_mul_of_nonneg_right hD0 (sq_nonneg (v 0))
    have d1 := mul_le_mul_of_nonneg_right hD1 (sq_nonneg (v 1))
    have c01 := hCross (t ^ 3) (v 0) (v 1) (pow_nonneg ht.le _) le_rfl
    have c02 := hCross (t ^ 4) (v 0) (v 2) (pow_nonneg ht.le _) (hPow (by decide))
    have c12 := hCross (t ^ 5) (v 1) (v 2) (pow_nonneg ht.le _) (hPow (by decide))
    norm_num [dotProduct, Matrix.mulVec, triclinicGram, Fin.sum_univ_three]
    nlinarith only [d0, d1, c01, c02, c12, mul_pos hD hV]

/-- Rational independence of the six entries forces the full integer
Gram stabilizer to be exactly the identity and inversion. -/
theorem triclinic_gram_stabilizer (g : Fin 6 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * triclinicGram g * cpgCast M = triclinicGram g ↔ M = 1 ∨ M = -1 := by
  constructor
  · intro h
    have hb := triclinic_basis_gram_preserved g hg M h
    have hd := triclinic_gram_diagonal_constraints M hb
    let d (i : Fin 3) := M i i
    have hMd : M = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d]
      · have hn : M i j * M i j = 0 := by simpa only [hij, ite_false] using hd i j
        simp [hij, (mul_eq_zero.mp hn).elim id id]
    have hSign (i : Fin 3) : d i * d i = 1 := by simpa [d] using hd i i
    have h01 : d 0 * d 1 = 1 := by
      have hEntry := congrArg (fun A : TriclinicMatrix => A 0 1) (hb 3)
      simpa [hMd, triclinicBasisGram, triclinicGram, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Pi.single_apply, Fin.sum_univ_three] using hEntry
    have h02 : d 0 * d 2 = 1 := by
      have hEntry := congrArg (fun A : TriclinicMatrix => A 0 2) (hb 4)
      simpa [hMd, triclinicBasisGram, triclinicGram, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Pi.single_apply, Fin.sum_univ_three] using hEntry
    have hCommon (i : Fin 3) : d i = d 0 := by
      have hp : d 0 * d i = 1 := by
        fin_cases i
        · exact hSign 0
        · exact h01
        · exact h02
      have hn : d 0 ≠ 0 := by intro hz; simp [hz] at h01
      exact mul_left_cancel₀ hn (hp.trans (hSign 0).symm)
    have hChoice : d 0 = 1 ∨ d 0 = -1 := sq_eq_one_iff.mp (by simpa [pow_two] using hSign 0)
    rw [hMd]
    rcases hChoice with hs | hs
    · left
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, hCommon i, hs]
    · right
      ext i j
      by_cases hij : i = j
      · subst j
        simpa using (hCommon i).trans hs
      · simp [hij]
  · rintro (rfl | rfl) <;> simp

/-- The first six powers of a suitable real parameter give a genuine
positive-definite Gram witness with rationally independent coefficients. -/
theorem triclinic_gram_positive_independent_exists :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧
      LinearIndependent ℚ (fun i : Fin 6 => t ^ (i : ℕ)) ∧
      (triclinicGram (fun i : Fin 6 => t ^ (i : ℕ))).PosDef := by
  obtain ⟨t, ht, hSmall, hTrans⟩ := triclinic_small_transcendental
  exact ⟨t, ht, hSmall, triclinic_powers_independent hTrans, triclinic_witness_positive ht hSmall⟩

end Coelestis.SolidState
