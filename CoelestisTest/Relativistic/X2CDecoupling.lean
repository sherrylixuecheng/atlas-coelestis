import Coelestis.Relativistic.X2CDecoupling

/-!
# Tests for RQ-10 · Exact two-component (X2C) decoupling

1. **The hypotheses can hold together**: the `2 × 2` real Hamiltonian `D = [[0, 1], [1, 0]]`
   (one large and one small component, `A = C = 0`, `B = 1`) with `X = 1` satisfies the
   decoupling equation `Bᴴ + C X − X A − X B X = 1 − 1 = 0`; `A` and `C` are Hermitian.
2. **Known answers** for this example: `R = R' = 1/√2` (from `cfc`), so `U` is the rotation
   `(1/√2) [[1, −1], [1, 1]]`; the X2C blocks are `h₊ = 1` and `h₋ = −1`, and `spectrum D = {1, −1}`
   (the eigenvalues of `[[0, 1], [1, 0]]`), as the main theorems give.
3. **Known answer**: with no coupling to undo, `X = 0`, the renormalization is `R = 1` and the
   decoupling matrix is `U = 1`.
-/

namespace Coelestis.Relativistic.X2CTest

open Matrix

/-- The `1 × 1` matrix with entry `1`, used for `B` and `X`. -/
abbrev one₁ : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem riccati_example :
    one₁ᴴ + (0 : Matrix (Fin 1) (Fin 1) ℝ) * one₁ - one₁ * 0 - one₁ * one₁ * one₁ = 0 := by
  simp

/-- Test 1: the hypotheses of `x2c_blockDiagonal` are satisfiable. -/
example : ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 1) ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ),
    A.IsHermitian ∧ C.IsHermitian ∧ Bᴴ + C * X - X * A - X * B * X = 0 :=
  ⟨0, one₁, 0, one₁, isHermitian_zero, isHermitian_zero, riccati_example⟩

/-- Test 2a: `R = (1 + 1)^(−1/2) = 1/√2`. -/
theorem x2cRenorm_one : x2cRenorm one₁ = algebraMap ℝ _ (Real.sqrt 2)⁻¹ := by
  have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) + one₁ᴴ * one₁ = algebraMap ℝ _ 2 := by
    rw [Algebra.algebraMap_eq_smul_one, two_smul]; simp
  rw [x2cRenorm, h, cfc_algebraMap]

theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Test 2b: the X2C upper block is `h₊ = 1`. -/
theorem x2cUpper_example : x2cUpper 0 one₁ 0 one₁ = 1 := by
  rw [x2cUpper, x2cRenorm_one]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, algebraMap_matrix_apply]
  rw [show (Real.sqrt 2)⁻¹ * (1 + 1) * (Real.sqrt 2)⁻¹ = 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹)
    by ring, sqrt_two_inv_sq]; norm_num

/-- Test 2c: the lower block is `h₋ = −1`. -/
theorem x2cLower_example : x2cLower 0 one₁ 0 one₁ = -1 := by
  have : one₁ᴴ = one₁ := by simp
  rw [x2cLower, this, x2cRenorm_one]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, algebraMap_matrix_apply]
  rw [show (Real.sqrt 2)⁻¹ * (-1 - 1) * (Real.sqrt 2)⁻¹ =
    -2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) by ring, sqrt_two_inv_sq]; norm_num

/-- Test 2d: via the main theorems, `spectrum [[0, 1], [1, 0]] = {1, −1}`. -/
example : spectrum ℝ (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) one₁ one₁ᴴ 0) = {1, -1} := by
  rw [x2c_spectrum 0 one₁ 0 one₁ isHermitian_zero isHermitian_zero riccati_example,
    x2cUpper_example, x2cLower_example, ← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)),
    ← map_neg, spectrum.scalar_eq, spectrum.scalar_eq]
  rfl

/-- Test 2e: the decoupled matrix is `diag(1, −1)`. -/
example : (x2cUnitary one₁)ᴴ * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) one₁ one₁ᴴ 0 *
    x2cUnitary one₁ = fromBlocks 1 0 0 (-1) := by
  rw [x2c_blockDiagonal 0 one₁ 0 one₁ isHermitian_zero isHermitian_zero riccati_example,
    x2cUpper_example, x2cLower_example]

/-- Test 3: for `X = 0` the renormalization is `R = 1`. -/
theorem x2cRenorm_zero : x2cRenorm (0 : Matrix (Fin 2) (Fin 3) ℂ) = 1 := by
  rw [x2cRenorm, conjTranspose_zero, Matrix.zero_mul, add_zero,
    ← map_one (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℂ)), cfc_algebraMap]
  simp

/-- Test 3b: for `X = 0` the decoupling matrix is `U = 1`. -/
example : x2cUnitary (0 : Matrix (Fin 2) (Fin 3) ℂ) = 1 := by
  have h : x2cRenorm (0 : Matrix (Fin 2) (Fin 3) ℂ)ᴴ = 1 := by
    rw [x2cRenorm, conjTranspose_conjTranspose, conjTranspose_zero, Matrix.mul_zero, add_zero,
      ← map_one (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ)), cfc_algebraMap]
    simp
  rw [x2cUnitary, x2cRenorm_zero, h, ← fromBlocks_one]
  simp

end Coelestis.Relativistic.X2CTest
