import Coelestis.Symmetry.RennerPseudoJahnTeller

/-! Known answers for SY-17. The Π doublet is unsplit at q = 0 and has gap 2 at
q = 1. In the pseudo-Jahn–Teller block with Δ = 3, k = 1 and F = 2, the exact
lower energy at q = 1 is −1/2. -/

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry Matrix

set_option autoImplicit false

private def bending : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]

private theorem bending_even (q : ℝ) :
    rennerBendingBlock 0 0 bending (-q) = rennerBendingBlock 0 0 bending q := by
  simp [rennerBendingBlock]

private theorem bending_reflection (q : ℝ) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * rennerBendingBlock 0 0 bending q =
      rennerBendingBlock 0 0 bending q * !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rennerBendingBlock, bending, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.reduceFinMk]

private theorem bending_split : bending 0 0 ≠ bending 1 1 := by
  norm_num [bending]

example : rennerBendingBlock 0 0 bending 0 = 0 ∧
    rennerBendingBlock 0 0 bending 1 = !![3, 0; 0, 1] := by
  constructor
  · simp [rennerBendingBlock]
  · simpa [bending] using
      ((renner_teller_quadratic_splitting 0 0 bending bending_even bending_reflection
        bending_split).2 1).1

example : pseudoJahnTellerLower 0 3 1 2 1 = -(1 / 2 : ℝ) := by
  have hSqrt : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (5 : ℝ))]
  norm_num [pseudoJahnTellerLower, hSqrt]

example : ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < |q| → |q| < δ →
    pseudoJahnTellerLower 0 3 1 2 q < 0 := by
  exact (pseudo_jahn_teller_instability 0 3 1 2 (by norm_num) (by norm_num)).2 (by norm_num)

end CoelestisTest.Symmetry
