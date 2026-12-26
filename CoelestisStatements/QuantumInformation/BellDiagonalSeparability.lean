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
  sorry

/-- A product decomposition of one correlated Pauli pair. -/
theorem pauliProjection_pair (i : Fin 3) (s : ℝ) :
    pauliProjection i 1 ⊗ₖ pauliProjection i s + pauliProjection i (-1) ⊗ₖ pauliProjection i (-s) =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (s : ℂ) • (bellPauli i ⊗ₖ bellPauli i)) := by
  sorry

/-- Every Bell-diagonal matrix is a combination of products; the coefficients are nonnegative on
the octahedron `|t₁| + |t₂| + |t₃| ≤ 1`. -/
theorem bellDiagonal_product_decomposition (t : Fin 3 → ℝ) :
    bellDiagonal t =
      (∑ i, ((|t i| / 2 : ℝ) : ℂ) •
        (pauliProjection i 1 ⊗ₖ pauliProjection i (SignType.sign (t i) : ℝ) +
          pauliProjection i (-1) ⊗ₖ pauliProjection i (-(SignType.sign (t i) : ℝ)))) +
      (((1 - ∑ i, |t i|) / 4 : ℝ) : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  sorry

/-- Positivity and positivity of the partial transpose force the octahedron. -/
theorem correlation_octahedron_of_ppt (t : Fin 3 → ℝ) (hPSD : (bellDiagonal t).PosSemidef)
    (hPPT : (transposeSecond (bellDiagonal t)).PosSemidef) : ∑ i, |t i| ≤ 1 := by
  sorry

end Coelestis.QuantumInformation
