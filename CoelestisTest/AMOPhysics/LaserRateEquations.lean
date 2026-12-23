import Coelestis.AMOPhysics.LaserRateEquations

/-!
# Tests for AM-29 · Laser rate equations

Known answers with `G = τ_c = τ = 1`: threshold inversion `N_th = 1`, threshold pump `R_th = 1`,
and at pump `R = 3` the lasing photon number is `2`, with `(1, 2)` a steady state. Non-vacuity:
the hypotheses of the above- and below-threshold statements hold together at `R = 3` and
`R = 1/2`, and the non-lasing instability eigenvalue at `R = 3` is `G R τ − 1/τ_c = 2`.
-/

namespace Coelestis.AMOPhysics.Test

example : thresholdInversion 1 1 = 1 := by norm_num [thresholdInversion]

example : thresholdPump 1 1 1 = 1 := by norm_num [thresholdPump, thresholdInversion]

example : lasingPhotonNumber 3 1 1 1 = 2 := by
  norm_num [lasingPhotonNumber, thresholdPump, thresholdInversion]

example : IsSteadyState 3 1 1 1 1 2 := by
  norm_num [IsSteadyState, inversionRate, photonRate]

example : IsSteadyState 3 1 1 1 3 0 := by
  norm_num [IsSteadyState, inversionRate, photonRate]

example : ¬ IsSteadyState 3 1 1 1 1 1 := by
  norm_num [IsSteadyState, inversionRate, photonRate]

/-- Above threshold (`R = 3 > R_th = 1`): exactly the two physical steady states. -/
example : {p : ℝ × ℝ | IsSteadyState 3 1 1 1 p.1 p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} =
    {(3, 0), (1, 2)} := by
  have h := (above_threshold_steadyStates 3 1 1 1 one_pos one_pos one_pos
    (by norm_num [thresholdPump, thresholdInversion])).1
  norm_num [lasingPhotonNumber, thresholdPump, thresholdInversion] at h
  exact h

/-- Below threshold (`R = 1/2 < 1`): only the non-lasing state. -/
example (N n : ℝ) (hSteady : IsSteadyState (1 / 2) 1 1 1 N n) (hn : 0 ≤ n) :
    N = 1 / 2 ∧ n = 0 := by
  have h := below_threshold_unique (1 / 2) 1 1 1 N n one_pos one_pos one_pos
    (by norm_num [thresholdPump, thresholdInversion]) hSteady hn
  simpa using h

/-- Output slope: `n/τ_c = R − R_th = 2` at `R = 3`. -/
example : lasingPhotonNumber 3 1 1 1 / 1 = 2 := by
  rw [(lasing_output_linear 3 1 1 1 one_pos).2]
  norm_num [thresholdPump, thresholdInversion]

/-- Non-lasing instability eigenvalue at `R = 3`. -/
example : Module.End.HasEigenvalue (rateJacobian 1 1 1 3 0).mulVecLin 2 := by
  have h := (nonlasing_unstable_above 3 1 1 1 one_pos one_pos one_pos
    (by norm_num [thresholdPump, thresholdInversion])).2.2
  norm_num at h
  exact h

/-- Jacobian at the lasing state for `R = 3`: trace `−3`, determinant `2`. -/
example : (rateJacobian 1 1 1 1 2).trace = -3 ∧ (rateJacobian 1 1 1 1 2).det = 2 := by
  constructor
  · rw [Matrix.trace_fin_two]; norm_num [rateJacobian]
  · rw [Matrix.det_fin_two]; norm_num [rateJacobian]

end Coelestis.AMOPhysics.Test
