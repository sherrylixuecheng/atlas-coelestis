import Coelestis.ClassicalMechanics.MoserLocalTrajectories

/-! CM-25 · A constant nonsingular matrix and zero primitive meet the flow hypotheses. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set
open scoped Matrix ContDiff

example : moserVelocity (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 0) = 0 := by
  ext i
  simp [moserVelocity, Matrix.vecMul, dotProduct]

example : ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) r,
      ∃ φ : ℝ → Fin 2 → ℝ, φ 0 = x ∧
        ∀ t ∈ Ioo (0 - ε) (0 + ε),
          HasDerivAt φ (moserVelocity (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 0)) t := by
  exact moser_local_trajectories (fun _ => 1) (fun _ _ => 0) 0 0
    (fun _ _ => contDiffAt_const) (fun _ => contDiffAt_const)
    (by rw [Matrix.det_one]; norm_num)

/-- CM-52: with `Ω = 1` and the nonzero constant primitive `α = (1, 2)`, the Moser velocity is
`(-1, -2)`, so every local trajectory supplied by the theorem moves with nonzero velocity. -/
example : moserVelocity (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] = ![-1, -2] ∧
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) r,
      ∃ φ : ℝ → Fin 2 → ℝ, φ 0 = x ∧
        ∀ t ∈ Ioo (0 - ε) (0 + ε),
          HasDerivAt φ (moserVelocity (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2]) t := by
  refine ⟨?_, moser_local_trajectories (fun _ => 1) (fun _ => ![1, 2]) 0 0
    (fun _ _ => contDiffAt_const) (fun _ => contDiffAt_const)
    (by rw [Matrix.det_one]; norm_num)⟩
  ext i
  fin_cases i <;> simp [moserVelocity]

end Coelestis.ClassicalMechanics
