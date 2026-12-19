import Coelestis.ContinuumMechanics.KolmogorovForcedLimit

open Coelestis.ContinuumMechanics

-- For g(s)=s at r=1 the Cauchy–Schwarz and gradient bounds saturate.
example : |6 * (1:ℝ) * 2 / 1| ≤ 12 * 1 * (Real.sqrt 1 / 1 * Real.sqrt (1 * 1)) := by
  have h := (hasDerivAt_id' (1 : ℝ)).norm_sq
  have d : HasDerivAt (fun s : ℝ => ‖s‖ ^ 2) 2 1 := by
    simpa [Real.inner_apply] using h
  exact khm_viscous_rms (E := ℝ) (g := fun s => s) (ν := 1) (G := 1)
    (U := 1) zero_lt_one zero_le_one (hasDerivAt_id' _) d (by simp) (by simp)

example : |6 * (1:ℝ) * 2 / 1| = 12 * 1 * (Real.sqrt 1 / 1 * Real.sqrt (1 * 1)) := by
  norm_num
