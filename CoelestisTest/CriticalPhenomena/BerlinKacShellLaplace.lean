import Coelestis.CriticalPhenomena.BerlinKacShellLaplace

/-!
# Tests for CP-19 · Berlin–Kac soft-shell Laplace estimate

* Known answers: the Gaussian action of zero couplings at `z = 1`, and shell membership
  of the constant unit configuration.
* Non-vacuity: for 32 free spins (`lam = 0`) the saddle hypotheses
  (`z = 1`, `m = 1`, `δ = 1`) hold together, including the large-volume condition
  `4 exp (-2) ≤ 1`, so the two-sided estimate applies.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena.Test

open Real Matrix

/-- Known answer: one free spin at multiplier `z = 1` has action `1/2 + log (2π) / 2`. -/
example : berlinKacGaussianAction (fun _ : Fin 1 => (0 : ℝ)) 1 =
    1 / 2 + Real.log (2 * π) / 2 := by
  simp [berlinKacGaussianAction]

/-- Known answer: the constant unit configuration lies on the sphere `‖s‖² = N` (`δ = 0`). -/
example : (fun _ : Fin 3 => (1 : ℝ)) ∈ berlinKacShell (Fin 3) 0 := by
  simp [berlinKacShell]

/-- Known answer: a configuration with `‖s‖² = 4 N` is outside the shell with `δ = 1`. -/
example : (fun _ : Fin 3 => (2 : ℝ)) ∉ berlinKacShell (Fin 3) 1 := by
  simp [berlinKacShell]
  norm_num

private lemma four_exp_neg_two_le_one : 4 * Real.exp (-2) ≤ 1 := by
  have h : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [Real.exp_neg]
  have hpos := Real.exp_pos 2
  rw [mul_inv_le_iff₀ hpos]
  linarith

/-- Non-vacuity: all hypotheses of the two-sided estimate hold for 32 free spins. -/
example :
    |Real.log (berlinKacShellPartition (fun _ : Fin 32 => (0 : ℝ)) 1) -
        berlinKacGaussianAction (fun _ : Fin 32 => (0 : ℝ)) 1| ≤
      |(1 : ℝ)| * (Fintype.card (Fin 32) : ℝ) * 1 / 2 + Real.log 2 := by
  refine berlinKacShellPartition_log_near_action _ 1 1 1 one_pos (fun _ => by norm_num)
    (by simp) zero_le_one le_rfl ?_
  have := four_exp_neg_two_le_one
  simp only [Fintype.card_fin]
  norm_num
  linarith

/-- Non-vacuity of the matrix form: the zero coupling matrix is symmetric and the upper
bound applies with `z = 1`. -/
example :
    ∫ s in berlinKacShell (Fin 2) (1 / 2),
        Real.exp ((1 / 2) * (s ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ s))) ≤
      Real.exp (|(1 : ℝ)| * (Fintype.card (Fin 2) : ℝ) * (1 / 2) / 2) *
        Real.exp (1 * (Fintype.card (Fin 2) : ℝ) / 2) *
        Real.sqrt ((2 * π) ^ Fintype.card (Fin 2) /
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 0).det) := by
  have hA : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_zero
  refine berlinKacShell_matrix_le 0 hA (1 / 2) 1 fun i => ?_
  have h := hA.eigenvalues_eq i
  simp at h
  rw [h]; norm_num

end Coelestis.CriticalPhenomena.Test
