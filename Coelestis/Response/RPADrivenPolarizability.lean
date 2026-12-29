import Coelestis.Response.RPAStability

/-!
# RS-09 / RS-08 · Driven finite real Casida response

The supplied real RPA blocks determine driven equations for the sum and
difference of the excitation and de-excitation amplitudes. If the difference
block is positive definite and the shifted Casida matrix is invertible,
the equations have a unique solution and give the weighted Casida resolvent
for the directional response. With a positive-definite sum block the
zero-frequency response is the inverse sum-block quadratic form appearing
in the static RHF polarizability when the sum block is its CPHF Hessian.

The proof eliminates the difference amplitude and conjugates the reduced
sum equation by the positive square root of the difference block. The block
model and the real driving vector are inputs.
-/

set_option autoImplicit false

open Matrix
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The off-resonant driven RPA equations have a unique solution, with the
directional response given by the weighted Casida resolvent. -/
theorem rpaDriven_casida_response
    (A B : Matrix m m ℝ) (b : m → ℝ) (ω : ℝ) (hS : (A - B).PosDef)
    (hOff : IsUnit (QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix m m ℝ))) :
    let J := CFC.sqrt (A - B)
    let K := QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix m m ℝ)
    let z := K⁻¹ *ᵥ (J *ᵥ b)
    let s := J *ᵥ z
    let d := ω • ((A - B)⁻¹ *ᵥ s)
    ((A + B) *ᵥ s - ω • d = b) ∧
      ((A - B) *ᵥ d - ω • s = 0) ∧
      (∀ p q : m → ℝ, (A + B) *ᵥ p - ω • q = b →
        (A - B) *ᵥ q - ω • p = 0 → p = s ∧ q = d) ∧
      4 * (b ⬝ᵥ s) = 4 * ((J *ᵥ b) ⬝ᵥ z) := by
  dsimp only
  let S := A - B
  let P := A + B
  let J := CFC.sqrt S
  let K := QM.ManyBody.casidaMatrix A B - ω ^ 2 • (1 : Matrix m m ℝ)
  let L := P - ω ^ 2 • S⁻¹
  let z := K⁻¹ *ᵥ (J *ᵥ b)
  let s := J *ᵥ z
  let d := ω • (S⁻¹ *ᵥ s)
  change P *ᵥ s - ω • d = b ∧ S *ᵥ d - ω • s = 0 ∧
    (∀ p q : m → ℝ, P *ᵥ p - ω • q = b → S *ᵥ q - ω • p = 0 → p = s ∧ q = d) ∧
    4 * (b ⬝ᵥ s) = 4 * ((J *ᵥ b) ⬝ᵥ z)
  have hJJ : J * J = S :=
    CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hJJunit : IsUnit (J * J) := by rw [hJJ]; exact hS.isUnit
  have hJ : IsUnit J := isUnit_of_mul_isUnit_left hJJunit
  have hJD : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hJ
  have hSD : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hKD : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hOff
  have hJJi : J * J⁻¹ = 1 := mul_nonsing_inv J hJD
  have hJiJ : J⁻¹ * J = 1 := nonsing_inv_mul J hJD
  have hSSi : S * S⁻¹ = 1 := mul_nonsing_inv S hSD
  have hSiS : S⁻¹ * S = 1 := nonsing_inv_mul S hSD
  have hKKi : K * K⁻¹ = 1 := mul_nonsing_inv K hKD
  have hSiJ : S⁻¹ * J = J⁻¹ := by
    calc
      S⁻¹ * J = (S⁻¹ * S) * J⁻¹ := by
        rw [← hJJ, Matrix.mul_assoc, Matrix.mul_assoc, hJJi, Matrix.mul_one]
      _ = J⁻¹ := by rw [hSiS, Matrix.one_mul]
  have hSandwich : J * S⁻¹ * J = 1 := by rw [Matrix.mul_assoc, hSiJ, hJJi]
  have hK : J * L * J = K := by
    change J * (P - ω ^ 2 • S⁻¹) * J = J * P * J - ω ^ 2 • (1 : Matrix m m ℝ)
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hSandwich]
  have hLJ : L * J = J⁻¹ * K := by
    rw [← hK, ← Matrix.mul_assoc J⁻¹ (J * L) J, ← Matrix.mul_assoc J⁻¹ J L,
      hJiJ, Matrix.one_mul]
  have hLJunit : IsUnit (L * J) := by
    rw [hLJ]
    exact (isUnit_nonsing_inv_iff.mpr hJ).mul hOff
  have hL : IsUnit L := isUnit_of_mul_isUnit_left hLJunit
  have hSolve : L *ᵥ s = b := by
    change L *ᵥ (J *ᵥ z) = b
    rw [mulVec_mulVec z L J, hLJ, ← mulVec_mulVec z J⁻¹ K]
    change J⁻¹ *ᵥ (K *ᵥ (K⁻¹ *ᵥ (J *ᵥ b))) = b
    rw [mulVec_mulVec (J *ᵥ b) K K⁻¹, hKKi, one_mulVec,
      mulVec_mulVec b J⁻¹ J, hJiJ, one_mulVec]
  have hSecond : S *ᵥ d - ω • s = 0 := by
    change S *ᵥ (ω • (S⁻¹ *ᵥ s)) - ω • s = 0
    rw [mulVec_smul, mulVec_mulVec, hSSi, one_mulVec, sub_self]
  have hFirst : P *ᵥ s - ω • d = b := by
    simpa only [L, d, sub_mulVec, smul_mulVec, one_mulVec, smul_smul, pow_two] using hSolve
  have hUnique (p q : m → ℝ) (hp : P *ᵥ p - ω • q = b) (hq : S *ᵥ q - ω • p = 0) :
      p = s ∧ q = d := by
    have hqEq : q = ω • (S⁻¹ *ᵥ p) := by
      have h := congrArg (fun w => S⁻¹ *ᵥ w) (sub_eq_zero.mp hq)
      simpa only [mulVec_mulVec, hSiS, one_mulVec, mulVec_smul] using h
    have hpEq : L *ᵥ p = b := by
      simpa only [L, hqEq, sub_mulVec, smul_mulVec, one_mulVec, smul_smul, pow_two] using hp
    have hps : p = s := mulVec_injective_iff_isUnit.mpr hL (hpEq.trans hSolve.symm)
    exact ⟨hps, by rw [hqEq, hps]⟩
  have hJs : J.IsSymm := isHermitian_iff_isSymm.mp
    ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian)
  refine ⟨hFirst, hSecond, hUnique, ?_⟩
  change 4 * (b ⬝ᵥ (J *ᵥ z)) = 4 * ((J *ᵥ b) ⬝ᵥ z)
  rw [dotProduct_mulVec, ← vecMul_transpose J b, hJs.eq]


/-- For two positive-definite real RPA blocks the zero-frequency weighted
Casida resolvent equals the static inverse sum-block quadratic form. -/
theorem rpaDriven_casida_zero_frequency
    (A B : Matrix m m ℝ) (b : m → ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let J := CFC.sqrt (A - B)
    4 * ((J *ᵥ b) ⬝ᵥ ((QM.ManyBody.casidaMatrix A B)⁻¹ *ᵥ (J *ᵥ b))) =
      4 * (b ⬝ᵥ ((A + B)⁻¹ *ᵥ b)) := by
  dsimp only
  let J := CFC.sqrt (A - B)
  let C := QM.ManyBody.casidaMatrix A B
  let s := J *ᵥ (C⁻¹ *ᵥ (J *ᵥ b))
  have hOff : IsUnit (C - (0 : ℝ) ^ 2 • (1 : Matrix m m ℝ)) := by
    simpa only [zero_pow two_ne_zero, zero_smul, sub_zero] using
      (QM.ManyBody.casidaMatrix_posDef hP hS).isUnit
  obtain ⟨hFirst, _, _, hWeighted⟩ := rpaDriven_casida_response A B b 0 hS hOff
  have hPsum : (A + B) *ᵥ s = b := by
    simpa only [zero_pow two_ne_zero, zero_smul, sub_zero, s, C, J] using hFirst
  have hPD : IsUnit (A + B).det := (isUnit_iff_isUnit_det _).mp hP.isUnit
  have hs : s = (A + B)⁻¹ *ᵥ b := by
    have h := congrArg (fun w => (A + B)⁻¹ *ᵥ w) hPsum
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hPD, one_mulVec] using h
  have hw : 4 * (b ⬝ᵥ s) = 4 * ((J *ᵥ b) ⬝ᵥ (C⁻¹ *ᵥ (J *ᵥ b))) := by
    simpa only [zero_pow two_ne_zero, zero_smul, sub_zero, s, C, J] using hWeighted
  change 4 * ((J *ᵥ b) ⬝ᵥ (C⁻¹ *ᵥ (J *ᵥ b))) = _
  rw [← hw, hs]


end Coelestis.Response
