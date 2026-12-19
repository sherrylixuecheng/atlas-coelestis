import Coelestis.SoftMatter.FrankOrthogonalClassification

/-! # PS-15 · A nonzero invariant splay density on a tangent jet -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter Matrix

private def splayCoefficients : FrankQuadraticCoefficients where
  ss := 1
  tt := 0
  xx := 0
  yy := 0
  ee := 0
  ff := 0
  st := 0
  sx := 0
  sy := 0
  se := 0
  sf := 0
  tx := 0
  ty := 0
  te := 0
  tf := 0
  xy := 0
  xe := 0
  xf := 0
  ye := 0
  yf := 0
  ef := 0

example : FrankAlignedOrthogonalInvariant splayCoefficients := by
  intro R A hOrthogonal hAxis hTangent
  have hOrthogonal' : Rᵀ * R = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hOrthogonal
  -- The invariant trace identity needs the rotated third diagonal to vanish.
  have hAxisT : Pi.single 2 (1 : ℝ) ᵥ* Rᵀ = Pi.single 2 1 := by
    rw [Matrix.vecMul_transpose, hAxis]
  have hRow : Pi.single 2 (1 : ℝ) ᵥ* A = 0 := by
    funext j
    simpa [Matrix.vecMul, single_one_dotProduct] using hTangent j
  have hRow' : Pi.single 2 (1 : ℝ) ᵥ* (R * A * Rᵀ) = 0 := by
    have hRowR : Pi.single 2 (1 : ℝ) ᵥ* R = Pi.single 2 1 := by
      calc
        _ = (Pi.single 2 (1 : ℝ) ᵥ* Rᵀ) ᵥ* R := by rw [hAxisT]
        _ = Pi.single 2 1 := by rw [Matrix.vecMul_vecMul, hOrthogonal', Matrix.vecMul_one]
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hRowR, hRow, Matrix.zero_vecMul]
  have h22 : (R * A * Rᵀ) 2 2 = 0 := by
    simpa [Matrix.vecMul, single_one_dotProduct] using congrFun hRow' 2
  have hTrace : (R * A * Rᵀ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hOrthogonal', one_mul]
  norm_num [frankAlignedDensity, frankQuadratic, splayCoefficients]
  congr 1
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h22, hTangent 2] using hTrace

example : frankAlignedDensity splayCoefficients (frankJet 1 2 3 4 5 6) = 25 := by
  norm_num [frankAlignedDensity, frankQuadratic, splayCoefficients, frankJet]

end CoelestisTest.SoftMatter
