import Coelestis.Embedding.DMFTSecondOrderLocality

/-!
# Tests for EM-11 · Second-order self-energy shell suppression

A singleton shell with dimension four and distance one has three nonzero lines saturating
the bound. A separate known-answer check uses unequal lines and an interaction of magnitude two.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

private noncomputable def testLine (_ : Fin 2) : ℂ := ((1 / 2 : ℝ) : ℂ)

private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The shell-count hypothesis for `K = 1/4`, `d = 3`, `r = 1`. -/
private lemma count_hyp :
    ((({1} : Finset (Fin 2)).card : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (((3 : ℕ) : ℝ) + 1) ^ 1 := by
  push_cast
  norm_num

/-- The line hypotheses for `C = 1`: each line has modulus `1/2 = 1/√4`. -/
private lemma line_hyp : ∀ j ∈ ({1} : Finset (Fin 2)),
    ‖testLine j‖ ≤ 1 / (Real.sqrt (((3 : ℕ) : ℝ) + 1)) ^ 1 ∧
    ‖testLine j‖ ≤ 1 / (Real.sqrt (((3 : ℕ) : ℝ) + 1)) ^ 1 ∧
    ‖testLine j‖ ≤ 1 / (Real.sqrt (((3 : ℕ) : ℝ) + 1)) ^ 1 := by
  push_cast
  norm_num [testLine, sqrt_four]

/-- EM-11.1 on the singleton shell with `U = 2`: the bound is `4 · (1/4) · 1 / 2 = 1/2`. -/
example :
    ∑ j ∈ ({1} : Finset (Fin 2)),
        ‖hubbardSecondOrderTerm 2 (testLine j) (testLine j) (testLine j)‖ ≤
      ‖(2 : ℝ)‖ ^ 2 * (1 / 4) * 1 ^ 3 / (Real.sqrt (((3 : ℕ) : ℝ) + 1)) ^ 1 :=
  hubbardSecondOrder_shell_bound {1} 3 1 2 1 (1 / 4) testLine testLine testLine zero_le_one
    count_hyp line_hyp

/-- Known answer: the singleton term is `‖−4 · (1/2)³‖ = 1/2`, so the bound is saturated. -/
example : hubbardSecondOrderTerm 2 (testLine 1) (testLine 1) (testLine 1) = -1 / 2 := by
  norm_num [hubbardSecondOrderTerm, testLine]

/-- A reverse line with the opposite sign changes the sign of the term. -/
example : hubbardSecondOrderTerm 2 (1 / 2) (1 / 4) (-1 / 8) = 1 / 16 := by
  unfold hubbardSecondOrderTerm
  norm_num

end Coelestis.Embedding
