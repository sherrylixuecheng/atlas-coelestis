import Coelestis.CriticalPhenomena.BerlinKacHardSphere

/-!
# Tests for CP-19 · Berlin–Kac hard spherical constraint

* Known answers: for zero couplings the hard-sphere integral is the total surface measure
  `N · vol(unit ball)`; the radial factor for one spin is `√(1+δ) - √(1-δ)`; the quadratic form
  with unit couplings is the squared norm.
* Non-vacuity: for 256 free spins (`lam = 0`, `Λ = 0`) with `z = 1`, `m = 1`, `δ = 3/4`
  every hypothesis of `berlinKacHard_log_near_action_explicit` holds, including
  `4 exp (-9) ≤ 1`, so the estimate applies.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Metric Real

/-- Known answer: with unit couplings the quadratic form is the squared Euclidean norm. -/
example (x : EuclideanSpace ℝ (Fin 3)) : berlinKacQuad (fun _ => (1 : ℝ)) x = ‖x‖ ^ 2 := by
  simp [berlinKacQuad, EuclideanSpace.real_norm_sq_eq]

/-- Known answer: zero couplings give the total surface measure `N · vol(B)`. -/
example : berlinKacHardPartition (fun _ : Fin 3 => (0 : ℝ)) =
    3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) := by
  simp [berlinKacHardPartition, berlinKacQuad, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace]

/-- Known answer: the radial factor of a single spin is `√(1+δ) - √(1-δ)`. -/
example (δ : ℝ) : berlinKacRadialFactor (Fin 1) δ = √(1 + δ) - √(1 - δ) := by
  rw [berlinKacRadialFactor_eq]
  simp

/-- Non-vacuity: the hypotheses of the explicit hard-constraint estimate hold together for
256 free spins, so its conclusion is available. -/
example :
    |Real.log (berlinKacHardPartition (fun _ : Fin 256 => (0 : ℝ))) +
          ((Fintype.card (Fin 256) : ℝ)) / 2 * Real.log (Fintype.card (Fin 256)) -
          berlinKacGaussianAction (fun _ : Fin 256 => (0 : ℝ)) 1| ≤
      (|(1 : ℝ)| + 0 + 1) * (Fintype.card (Fin 256) : ℝ) * (3 / 4) / 2 + Real.log 2 +
        Real.log ((Fintype.card (Fin 256) : ℝ) / (2 * (3 / 4))) := by
  refine berlinKacHard_log_near_action_explicit (fun _ => 0) 0 (3 / 4) 1 1
    (fun _ => by simp) one_pos (fun _ => by simp) ?_ (by norm_num) (by norm_num)
    (by simp) ?_
  · simp
  · have h : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    have hpos := Real.exp_pos 9
    simp only [Fintype.card_fin]
    rw [show -((3 / 4 : ℝ) ^ 2 * 1 * ((256 : ℕ) : ℝ) / 16) = -9 by norm_num, Real.exp_neg]
    rw [mul_inv_le_iff₀ hpos]
    linarith

end Coelestis.CriticalPhenomena.Test

-- ==== appended: R-LEDGER-G (Claude Opus 5.5 medium, 2026-12-25) ====


open Coelestis.CriticalPhenomena Matrix in
/-- Known answer: the quadratic form of the identity matrix is the squared norm. -/
example (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp x ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp x) = ‖x‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]

open Coelestis.CriticalPhenomena Matrix in
/-- Witness: the theorem applies to the symmetric `2 × 2` exchange matrix. -/
example : ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.exp ((Fintype.card (Fin 2) : ℝ) / 2 * (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin 2)) ⬝ᵥ
        (!![0, 1; 1, 0] *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ (Fin 2)))))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
    berlinKacHardPartition (show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian by
      ext i j; fin_cases i <;> fin_cases j <;> rfl).eigenvalues :=
  berlinKacHard_matrix_eq _ _

