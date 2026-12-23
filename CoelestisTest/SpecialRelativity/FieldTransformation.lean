import Coelestis.SpecialRelativity.FieldTransformation

/-!
# Tests for SR-15 · Lorentz transformation of `E` and `B` and the field invariants

1. **The hypotheses can hold together**: with `c = 5` and `v⃗ = (3, 0, 0)` (so `|v⃗| < c`) the
   boost is a proper orthochronous Lorentz transformation, so `emField_invariants_proper` applies
   to a genuine boost; its Lorentz factor is `γ = 5/4`.
2. **Known answer** (pure electric field seen from a moving frame): for `E⃗ = (0, 1, 0)`, `B⃗ = 0`
   and the boost above, `E⃗' = (0, 5/4, 0) = γ E⃗` and `B⃗' = -γ v⃗ × E⃗ / c² = (0, 0, -3/20)`.
   Both invariants check: `E'² - c² B'² = 25/16 - 25 · 9/400 = 1 = E²` and `E⃗'·B⃗' = 0`.
3. **Known answer** (the sign of `E⃗·B⃗` needs `det Λ = 1`): for the parity matrix
   `η = diag(1, -1, -1, -1)` (a Lorentz transformation with `det η = -1`), `η F ηᵀ` has
   electric part `-E⃗` and magnetic part `B⃗`, so `E⃗'·B⃗' = -E⃗·B⃗`.
4. **Known answer** for the scalar invariant: `F_{μν}F^{μν} = 2 (B² - E²/c²)` is `-2` for
   `c = 1`, `E⃗ = (1, 0, 0)`, `B⃗ = 0`.
-/

namespace Coelestis.SpecialRelativity.Test.FieldTransformation

open Matrix
open Coelestis.SpecialRelativity

/-- `v⃗ = (3, 0, 0)`. -/
private def v3 : Fin 3 → ℝ := ![3, 0, 0]

/-- `E⃗ = (0, 1, 0)`. -/
private def Ey : Fin 3 → ℝ := ![0, 1, 0]

private theorem v3_lt : v3 ⬝ᵥ v3 < (5 : ℝ) ^ 2 := by
  simp [v3, dotProduct, Fin.sum_univ_three]; norm_num

/-- Test 1a: the boost with `c = 5`, `v⃗ = (3, 0, 0)` is proper orthochronous Lorentz. -/
private theorem boost_witness :
    vectorBoostMatrix 5 v3 ∈ LorentzGroup 3 ∧ (vectorBoostMatrix 5 v3).det = 1 ∧
      1 ≤ vectorBoostMatrix 5 v3 (Sum.inl 0) (Sum.inl 0) :=
  vectorBoostMatrix_properOrthochronous (by norm_num) v3_lt

/-- Test 1b: its Lorentz factor is `γ = 5/4`. -/
private theorem gamma_v3 : vectorBoostGamma 5 v3 = 5 / 4 := by
  have h : (1 : ℝ) - v3 ⬝ᵥ v3 / 5 ^ 2 = (4 / 5) ^ 2 := by
    simp [v3, dotProduct, Fin.sum_univ_three]; norm_num
  rw [vectorBoostGamma, h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 1c: the main theorem applies to this boost and any fields. -/
private theorem invariants_witness (E B : Fin 3 → ℝ) :
    electricPart 5 (vectorBoostMatrix 5 v3 * faradayMatrix 5 E B * (vectorBoostMatrix 5 v3)ᵀ) ⬝ᵥ
        magneticPart (vectorBoostMatrix 5 v3 * faradayMatrix 5 E B * (vectorBoostMatrix 5 v3)ᵀ) =
      E ⬝ᵥ B :=
  (emField_invariants_proper boost_witness.1 boost_witness.2.1 (by norm_num) E B).2

/-- Test 2a: `E⃗' = (0, 5/4, 0)`. -/
private theorem boosted_electric :
    electricPart 5 (vectorBoostMatrix 5 v3 * faradayMatrix 5 Ey 0 * (vectorBoostMatrix 5 v3)ᵀ) =
      ![0, 5 / 4, 0] := by
  rw [vectorBoost_electricPart (by norm_num), gamma_v3]
  funext i
  fin_cases i <;> simp [v3, Ey, cross_apply, dotProduct, Fin.sum_univ_three]

/-- Test 2b: `B⃗' = (0, 0, -3/20)`. -/
private theorem boosted_magnetic :
    magneticPart (vectorBoostMatrix 5 v3 * faradayMatrix 5 Ey 0 * (vectorBoostMatrix 5 v3)ᵀ) =
      ![0, 0, -3 / 20] := by
  rw [vectorBoost_magneticPart (by norm_num) v3_lt, gamma_v3]
  funext i
  fin_cases i <;> simp [v3, Ey, cross_apply, dotProduct] ; norm_num

/-- Test 2c: the invariants for these numbers: `E'² - c² B'² = 1 = E²` and `E⃗'·B⃗' = 0`. -/
private theorem boosted_invariants_numeric :
    (![0, 5 / 4, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 5 / 4, 0] - 5 ^ 2 * ((![0, 0, -3 / 20] : Fin 3 → ℝ) ⬝ᵥ
      ![0, 0, -3 / 20]) = Ey ⬝ᵥ Ey - 5 ^ 2 * ((0 : Fin 3 → ℝ) ⬝ᵥ 0) ∧
    (![0, 5 / 4, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, -3 / 20] = Ey ⬝ᵥ 0 := by
  simp [Ey, dotProduct, Fin.sum_univ_three]; norm_num

/-- Test 3: parity `η` (det `-1`) flips `E⃗` and keeps `B⃗`, so `E⃗·B⃗` changes sign. -/
private theorem parity_fields (c : ℝ) (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (minkowskiMatrix * faradayMatrix c E B * (minkowskiMatrix)ᵀ) = -E ∧
      magneticPart (minkowskiMatrix * faradayMatrix c E B * (minkowskiMatrix)ᵀ) = B := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [electricPart, magneticPart, faradayMatrix, minkowskiMatrix,
      LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Matrix.diagonal_apply] <;>
    field_simp

private theorem parity_det : (minkowskiMatrix : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ).det = -1 := by
  simp [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.det_diagonal,
    Fintype.prod_sum_type]
  norm_num

/-- Test 4: `F_{μν}F^{μν} = -2` for `c = 1`, `E⃗ = (1, 0, 0)`, `B⃗ = 0`. -/
private theorem scalar_known : faradayScalar (faradayMatrix 1 ![1, 0, 0] 0) = -2 := by
  rw [faradayScalar_faradayMatrix]
  simp [dotProduct, Fin.sum_univ_three]

end Coelestis.SpecialRelativity.Test.FieldTransformation
