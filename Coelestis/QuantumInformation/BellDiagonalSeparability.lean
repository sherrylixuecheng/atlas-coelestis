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

Draft author: Claude Opus 5.6. Unbuilt.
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
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [transposeSecond, bellDiagonal, bellPauli, Fin.sum_univ_three, Matrix.one_apply]

/-- A product decomposition of one correlated Pauli pair. -/
theorem pauliProjection_pair (i : Fin 3) (s : ℝ) :
    pauliProjection i 1 ⊗ₖ pauliProjection i s + pauliProjection i (-1) ⊗ₖ pauliProjection i (-s) =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (s : ℂ) • (bellPauli i ⊗ₖ bellPauli i)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pauliProjection, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Every Bell-diagonal matrix is a combination of products; the coefficients are nonnegative on
the octahedron `|t₁| + |t₂| + |t₃| ≤ 1`. -/
theorem bellDiagonal_product_decomposition (t : Fin 3 → ℝ) :
    bellDiagonal t =
      (∑ i, ((|t i| / 2 : ℝ) : ℂ) •
        (pauliProjection i 1 ⊗ₖ pauliProjection i (SignType.sign (t i) : ℝ) +
          pauliProjection i (-1) ⊗ₖ pauliProjection i (-(SignType.sign (t i) : ℝ)))) +
      (((1 - ∑ i, |t i|) / 4 : ℝ) : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hSign (i : Fin 3) : ((|t i| : ℝ) : ℂ) * ((SignType.sign (t i) : ℝ) : ℂ) = (t i : ℂ) := by
    rw [← Complex.ofReal_mul, abs_mul_sign]
  simp only [pauliProjection_pair, bellDiagonal]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fin.sum_univ_three]
  rw [← hSign 0, ← hSign 1, ← hSign 2]
  push_cast
  ring

private lemma bell_test_values (t : Fin 3 → ℝ) (hPSD : (bellDiagonal t).PosSemidef) :
    0 ≤ 1 + t 0 - t 1 + t 2 ∧ 0 ≤ 1 - t 0 + t 1 + t 2 ∧
      0 ≤ 1 + t 0 + t 1 - t 2 ∧ 0 ≤ 1 - t 0 - t 1 - t 2 := by
  have hTest (v : Fin 2 × Fin 2 → ℂ) : 0 ≤ (star v ⬝ᵥ (bellDiagonal t *ᵥ v)).re :=
    hPSD.re_dotProduct_nonneg v
  have h1 := hTest fun x => if x.1 = x.2 then 1 else 0
  have h2 := hTest fun x => if x.1 = x.2 then (if x.1 = 0 then 1 else -1) else 0
  have h3 := hTest fun x => if x.1 = x.2 then 0 else 1
  have h4 := hTest fun x => if x.1 = x.2 then 0 else (if x.1 = 0 then 1 else -1)
  simp [dotProduct, Matrix.mulVec, bellDiagonal, bellPauli, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.one_apply] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Positivity and positivity of the partial transpose force the octahedron. -/
theorem correlation_octahedron_of_ppt (t : Fin 3 → ℝ) (hPSD : (bellDiagonal t).PosSemidef)
    (hPPT : (transposeSecond (bellDiagonal t)).PosSemidef) : ∑ i, |t i| ≤ 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := bell_test_values t hPSD
  rw [transposeSecond_bellDiagonal] at hPPT
  obtain ⟨b1, b2, b3, b4⟩ := bell_test_values _ hPPT
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at b1 b2 b3 b4
  rw [Fin.sum_univ_three]
  rcases abs_cases (t 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    rcases abs_cases (t 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (t 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h0, h1, h2] <;> linarith

end Coelestis.QuantumInformation
