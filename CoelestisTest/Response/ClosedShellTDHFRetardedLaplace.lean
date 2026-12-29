import Coelestis.Response.ClosedShellTDHFRetardedLaplace

/-! # RS-09 · One-mode retarded Laplace response

The gap-two zero-ERI case has S = P = 2 with a unit drive. Its kernel
has Laplace transform 8/5 at parameter 1. -/

set_option autoImplicit false

open Matrix MeasureTheory Coelestis.Response
open scoped MatrixOrder

namespace CoelestisTest.Response

private def A : Matrix Unit Unit ℝ := diagonal fun _ => 2
private def B : Matrix Unit Unit ℝ := 0
private def b : Unit → ℝ := fun _ => 1

private theorem positiveA : A.PosDef := by
  rw [A, Matrix.posDef_diagonal_iff]
  intro i
  norm_num

private theorem hS : (A - B).PosDef := by simpa only [B, sub_zero] using positiveA

private theorem hP : (A + B).PosDef := by simpa only [B, add_zero] using positiveA

private theorem aScalar : A = (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
  ext i j
  cases i
  cases j
  norm_num [A, Matrix.one_apply]

private theorem casidaScalar :
    QM.ManyBody.casidaMatrix A B = (4 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
  let J := CFC.sqrt (A - B)
  have hJ2 : J * J = A - B :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS.posSemidef)
  change J * (A + B) * J = _
  rw [show A + B = (2 : ℝ) • (1 : Matrix Unit Unit ℝ) by simpa only [B, add_zero] using aScalar,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ2, B, sub_zero, aScalar, smul_smul]
  norm_num

private theorem driveNorm :
    let J := CFC.sqrt (A - B)
    (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = 2 := by
  dsimp only
  let J := CFC.sqrt (A - B)
  have hJ2 : J * J = A - B :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hJt : Jᵀ = J :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A - B))).isHermitian.isSymm.eq
  change (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = 2
  calc
    (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = (b ᵥ* J) ⬝ᵥ (J *ᵥ b) := by
      rw [← Matrix.mulVec_transpose, hJt]
    _ = b ⬝ᵥ ((J * J) *ᵥ b) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = 2 := by
      rw [hJ2, B, sub_zero]
      norm_num [b, A, dotProduct, Matrix.mulVec_diagonal]

private theorem shiftedInverse :
    (QM.ManyBody.casidaMatrix A B - (-((1 : ℝ) ^ 2)) • (1 : Matrix Unit Unit ℝ))⁻¹ =
      (1 / 5 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [casidaScalar]
  ext i j
  cases i
  cases j
  norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

private theorem resolventValue : rpaCasidaSpectralResponse A B b (-((1 : ℝ) ^ 2)) = 8 / 5 := by
  unfold rpaCasidaSpectralResponse
  dsimp only
  rw [shiftedInverse, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, driveNorm]
  norm_num

example :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix Unit Unit ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    let f t := Real.exp (-t) * rpaRetardedModalKernel ν d t
    IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi (0 : ℝ), f t) = 8 / 5 := by
  simpa only [one_mul, resolventValue] using rpa_retarded_kernel_laplace A B b 1 one_pos hS hP

end CoelestisTest.Response
