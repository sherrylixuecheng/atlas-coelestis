import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# MB-20 · Two-mode fermionic Bloch–Messiah pairing with invertible normal block

Write the transformed annihilators as `b = U a + V a†` in a fixed orthonormal basis
of two fermionic modes. The two matrix equations are the canonical anticommutation
conditions, and `W` is a two-sided inverse of the normal block `U`.

Then `W V` is skew-symmetric. In two modes it already consists of one pairing block.
The normalization equation rescales `U` into a unitary matrix, which factors out
of both blocks. The pairing amplitude retains its complex phase so the input basis
can stay fixed. This is the nonsingular two-mode case of Bloch and Messiah (1962).
The arbitrary-mode block decomposition and singular normal blocks require further results.
-/

namespace Coelestis.ManyBody

open Matrix

/-- The antisymmetric pairing block of two fermionic modes. -/
def fermionPairBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, z; -z, 0]

/-- The two CAR blocks have a common unitary factor and a normalized canonical pairing. -/
theorem blochMessiah_twoMode_of_inverse (U V W : Matrix (Fin 2) (Fin 2) ℂ)
    (hWU : W * U = 1) (hUW : U * W = 1)
    (hNormal : U * Uᴴ + V * Vᴴ = 1) (hPair : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) (q : ℂ),
      C * Cᴴ = 1 ∧ 0 < p ∧ p ^ 2 + Complex.normSq q = 1 ∧
        U = C * ((p : ℂ) • 1) ∧ V = C * fermionPairBlock q := by
  let K := W * V
  have hSkew : Kᵀ + K = 0 := by
    have hUTWT : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, hWU, transpose_one]
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => W * M * Wᵀ) hPair
    simpa only [mul_add, add_mul, mul_assoc, hUTWT, mul_one, ← mul_assoc W U,
      hWU, one_mul, mul_zero, zero_mul, K, transpose_mul] using h
  let z := K 0 1
  have hK : K = fermionPairBlock z := by
    have hEntry (i j : Fin 2) : K j i + K i j = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hSkew
    ext i j
    fin_cases i <;> fin_cases j
    · change K 0 0 = 0
      linear_combination (1 / 2 : ℂ) * hEntry 0 0
    · rfl
    · change K 1 0 = -K 0 1
      linear_combination hEntry 0 1
    · change K 1 1 = 0
      linear_combination (1 / 2 : ℂ) * hEntry 1 1
  have hV : V = U * fermionPairBlock z := by
    rw [← hK]
    change V = U * (W * V)
    rw [← mul_assoc, hUW, one_mul]
  have hGram : fermionPairBlock z * (fermionPairBlock z)ᴴ =
      (Complex.normSq z : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fermionPairBlock, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.mul_conj]
  have hScale : (1 + (Complex.normSq z : ℂ)) • (U * Uᴴ) = 1 := by
    rw [hV, conjTranspose_mul, mul_assoc U, ← mul_assoc (fermionPairBlock z), hGram] at hNormal
    rw [add_smul, one_smul]
    simpa only [Matrix.smul_mul, Matrix.mul_smul, one_mul] using hNormal
  let c := Real.sqrt (1 + Complex.normSq z)
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg z])
  have hcSq : c ^ 2 = 1 + Complex.normSq z := Real.sq_sqrt (by linarith [Complex.normSq_nonneg z])
  have hcSqC : (c : ℂ) * (c : ℂ) = 1 + (Complex.normSq z : ℂ) := by
    exact_mod_cast (by simpa only [pow_two] using hcSq : c * c = 1 + Complex.normSq z)
  have hcInv : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ hc.ne'
  refine ⟨(c : ℂ) • U, c⁻¹, ((c⁻¹ : ℝ) : ℂ) * z, ?_, inv_pos.mpr hc, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hcSqC] using hScale
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]
    calc
      _ = (c ^ 2)⁻¹ * (1 + Complex.normSq z) := by rw [inv_pow]; ring
      _ = 1 := by rw [← hcSq, inv_mul_cancel₀ (pow_ne_zero _ hc.ne')]
  · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, hcInv, one_smul]
  · have hBlock : fermionPairBlock (((c⁻¹ : ℝ) : ℂ) * z) =
        ((c⁻¹ : ℝ) : ℂ) • fermionPairBlock z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fermionPairBlock]
    rw [hBlock, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcInv, one_smul, ← hV]

end Coelestis.ManyBody
