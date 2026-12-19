import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Naimark dilation of a finite POVM (QI-09)

Stack the matrix square roots of the positive effects into one rectangular
matrix. Its columns are orthonormal, and compression of the coordinate
projections recovers the POVM. Singular effects are allowed. Proof by GPT-6.2
Sol medium.
-/

set_option autoImplicit false
open Matrix
open scoped MatrixOrder ComplexOrder
namespace Coelestis.QuantumInformation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

noncomputable def povmDilation (E : κ → Matrix ι ι ℂ) : Matrix (κ × ι) ι ℂ :=
  fun r i => CFC.sqrt (E r.1) r.2 i

def povmCoordinateProjector [DecidableEq κ] (a : κ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.diagonal fun r => if r.1 = a then 1 else 0

/-- Stacking all effect roots produces an isometric encoding. -/
theorem povm_dilation_isometry (E : κ → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hTotal : ∑ a, E a = 1) :
    (povmDilation E)ᴴ * povmDilation E = 1 := by
  classical
  rw [← hTotal]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (fun A : Matrix ι ι ℂ => A i j)
    (CFC.sqrt_mul_sqrt_self (E a) (hE a).nonneg)
  rw [Matrix.mul_apply] at h
  have hHerm : (CFC.sqrt (E a)).IsHermitian :=
    (CFC.sqrt_nonneg (E a)).posSemidef.isHermitian
  simp only [povmDilation, Matrix.conjTranspose_apply]
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : ℂ => z * CFC.sqrt (E a) k j) (hHerm.apply i k)

/-- Compressing an outcome projection through the dilation gives its effect. -/
theorem povm_dilation_compression [DecidableEq κ] (E : κ → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a : κ) :
    (povmDilation E)ᴴ * povmCoordinateProjector (ι := ι) a * povmDilation E = E a := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [povmCoordinateProjector, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    povmDilation]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq']
  have h := congrArg (fun A : Matrix ι ι ℂ => A i j)
    (CFC.sqrt_mul_sqrt_self (E a) (hE a).nonneg)
  rw [Matrix.mul_apply] at h
  have hHerm : (CFC.sqrt (E a)).IsHermitian :=
    (CFC.sqrt_nonneg (E a)).posSemidef.isHermitian
  simp only [Finset.mem_univ, ite_true]
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : ℂ => z * CFC.sqrt (E a) k j) (hHerm.apply i k)

end Coelestis.QuantumInformation
