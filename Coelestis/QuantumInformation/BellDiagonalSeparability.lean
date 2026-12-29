import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# QI-14 · PPT Bell-diagonal states are mixtures of product states

For `ρ(t) = ¼ (1 + Σ tᵢ σᵢ ⊗ σᵢ)`, partial transposition on the second factor flips the sign of
`t₂`. Positivity of `ρ(t)` and of its partial transpose, tested on the four Bell vectors, gives
`|t₁| + |t₂| + |t₃| ≤ 1`, and a point of this octahedron is an explicit nonnegative combination of
products of rank-one Pauli projections.

This is the final step of the two-qubit theorem. The reduction of an arbitrary state to this form
by invertible local filters, and closedness of the separable set, are not formalized here.

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

open scoped Kronecker ComplexOrder

/-- The three Pauli matrices. -/
noncomputable def bellPauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Bell-diagonal matrix with correlation vector `t`. -/
noncomputable def bellDiagonal (t : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ∑ i, (t i : ℂ) • (bellPauli i ⊗ₖ bellPauli i))

/-- Transposition of the second tensor factor. -/
def transposeSecond (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => M (x.1, y.2) (y.1, x.2)

/-- The projection `½ (1 + s σᵢ)`; it is a rank-one projection when `s = 1` or `s = -1`. -/
noncomputable def pauliProjection (i : Fin 3) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • bellPauli i)

/-- Partial transposition flips the middle correlation. -/
theorem transposeSecond_bellDiagonal (t : Fin 3 → ℝ) :
    transposeSecond (bellDiagonal t) = bellDiagonal ![t 0, -t 1, t 2] := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [transposeSecond, bellDiagonal, bellPauli, Matrix.kronecker_apply, Matrix.one_apply,
      Fin.sum_univ_three, smul_eq_mul] <;> ring

/-- A product decomposition of one correlated Pauli pair. -/
theorem pauliProjection_pair (i : Fin 3) (s : ℝ) :
    pauliProjection i 1 ⊗ₖ pauliProjection i s + pauliProjection i (-1) ⊗ₖ pauliProjection i (-s) =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (s : ℂ) • (bellPauli i ⊗ₖ bellPauli i)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [pauliProjection, Matrix.one_apply, smul_eq_mul]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂] <;> ring

/-- Every Bell-diagonal matrix is a combination of products; the coefficients are nonnegative on
the octahedron `|t₁| + |t₂| + |t₃| ≤ 1`. -/
theorem bellDiagonal_product_decomposition (t : Fin 3 → ℝ) :
    bellDiagonal t =
      (∑ i, ((|t i| / 2 : ℝ) : ℂ) •
        (pauliProjection i 1 ⊗ₖ pauliProjection i (SignType.sign (t i) : ℝ) +
          pauliProjection i (-1) ⊗ₖ pauliProjection i (-(SignType.sign (t i) : ℝ)))) +
      (((1 - ∑ i, |t i|) / 4 : ℝ) : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let I₄ := I₂ ⊗ₖ I₂
  have hSign (x : ℝ) : ((|x| : ℝ) : ℂ) * ((SignType.sign x : ℝ) : ℂ) = x := by
    exact_mod_cast (abs_mul_sign x)
  have hPair (i : Fin 3) :
      ((|t i| / 2 : ℝ) : ℂ) •
        (pauliProjection i 1 ⊗ₖ pauliProjection i (SignType.sign (t i) : ℝ) +
          pauliProjection i (-1) ⊗ₖ pauliProjection i (-(SignType.sign (t i) : ℝ))) =
      ((|t i| / 4 : ℝ) : ℂ) • I₄ +
        ((4⁻¹ : ℂ) * (t i : ℂ)) • (bellPauli i ⊗ₖ bellPauli i) := by
    rw [pauliProjection_pair, smul_smul, smul_add, smul_smul]
    have hScalar : ((|t i| / 2 : ℝ) : ℂ) * (2⁻¹ : ℂ) = ((|t i| / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    have hWeighted : ((|t i| / 4 : ℝ) : ℂ) * ((SignType.sign (t i) : ℝ) : ℂ) =
        (4⁻¹ : ℂ) * (t i : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← hSign (t i)]
      ring
    rw [hScalar, hWeighted]
  simp_rw [hPair]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  simp_rw [← smul_smul (4⁻¹ : ℂ), ← Finset.smul_sum]
  change (4⁻¹ : ℂ) • (I₄ + _) = ((∑ i, ((|t i| / 4 : ℝ) : ℂ)) • I₄ + _) +
    (((1 - ∑ i, |t i|) / 4 : ℝ) : ℂ) • I₄
  rw [smul_add, add_right_comm, ← add_smul]
  congr 1
  congr 1
  push_cast
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- Positivity and positivity of the partial transpose force the octahedron. -/
theorem correlation_octahedron_of_ppt (t : Fin 3 → ℝ) (hPSD : (bellDiagonal t).PosSemidef)
    (hPPT : (transposeSecond (bellDiagonal t)).PosSemidef) : ∑ i, |t i| ≤ 1 := by
  have bellBounds (u : Fin 3 → ℝ) (h : (bellDiagonal u).PosSemidef) :
      0 ≤ 1 + u 0 - u 1 + u 2 ∧ 0 ≤ 1 - u 0 + u 1 + u 2 ∧
      0 ≤ 1 + u 0 + u 1 - u 2 ∧ 0 ≤ 1 - u 0 - u 1 - u 2 := by
    let v (same : Bool) (s : ℂ) (i : Fin 2 × Fin 2) : ℂ :=
      if (i.1 = i.2) ↔ same = true then if i.1 = 0 then 1 else s else 0
    have h₀ := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (v true 1))).1
    have h₁ := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (v true (-1)))).1
    have h₂ := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (v false 1))).1
    have h₃ := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (v false (-1)))).1
    simp [v, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      bellDiagonal, bellPauli, Matrix.kronecker_apply, Matrix.one_apply, Fin.sum_univ_three,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im] at h₀ h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ⟨h₀, h₁, h₂, h₃⟩ := bellBounds t hPSD
  rw [transposeSecond_bellDiagonal] at hPPT
  have ⟨h₄, h₅, h₆, h₇⟩ := bellBounds ![t 0, -t 1, t 2] hPPT
  simp at h₄ h₅ h₆ h₇
  rw [Fin.sum_univ_three]
  rcases le_total (t 0) 0 with ht₀ | ht₀ <;>
    rcases le_total (t 1) 0 with ht₁ | ht₁ <;>
    rcases le_total (t 2) 0 with ht₂ | ht₂ <;>
    simp only [abs_of_nonpos, abs_of_nonneg, ht₀, ht₁, ht₂] <;> linarith

end Coelestis.QuantumInformation
