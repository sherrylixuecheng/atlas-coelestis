import Coelestis.Embedding.DMFTSecondOrderLocality

/-!
# Tests for EM-11 · Second-order self-energy shell suppression

A singleton shell with dimension four and distance one has three nonzero lines saturating
the bound. A separate known-answer check uses unequal lines and an interaction of magnitude two.
-/

namespace Coelestis.Embedding

private noncomputable def testLine (_ : Fin 2) : ℂ := ((1 / 2 : ℝ) : ℂ)

/-- The hypotheses hold with nonempty shell and nonzero propagators. -/
example :
    (0 : ℝ) ≤ 1 ∧
    ((({1} : Finset (Fin 2)).card : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * ((3 : ℝ) + 1) ^ 1 ∧
    ∀ j ∈ ({1} : Finset (Fin 2)),
      ‖testLine j‖ ≤ 1 / (Real.sqrt ((3 : ℝ) + 1)) ^ 1 ∧
      ‖testLine j‖ ≤ 1 / (Real.sqrt ((3 : ℝ) + 1)) ^ 1 ∧
      ‖testLine j‖ ≤ 1 / (Real.sqrt ((3 : ℝ) + 1)) ^ 1 := by
  have hSqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [testLine, hSqrt]

/-- A reverse line with the opposite sign changes the sign of the term. -/
example : hubbardSecondOrderTerm 2 (1 / 2) (1 / 4) (-1 / 8) = 1 / 16 := by
  unfold hubbardSecondOrderTerm
  norm_num

end Coelestis.Embedding
