import Coelestis.DefectsDiffusion.FisherCoupledTemporalMode

set_option autoImplicit false

open Coelestis.DefectsDiffusion

example : fisherTemporalMode 1 1 2 0 0 0 = 1 := by
  norm_num [fisherTemporalMode]

example : HasDerivAt (fun t => fisherTemporalMode 1 1 2 t 0 0) 1 0 := by
  simpa [fisherTemporalMode] using Real.hasDerivAt_exp (0 : ℝ)

/-- Non-vacuity with `s = D = D_gb = 1` and no leakage (`η = 0`): then `a = b = 1`,
and the bulk heat equation forces the second spatial derivative at the origin to
equal the temporal rate, `∂ₓ²C = 1`. -/
example : deriv (fun X => deriv (fun Y => fisherTemporalMode 1 1 1 0 Y 0) X) 0 = 1 := by
  obtain ⟨hBulk, -⟩ := Coelestis.DefectsDiffusion.fisher_coupled_temporal_mode 1 1 1 0
    one_pos one_pos one_pos le_rfl 0 0 0
  have hb : Real.sqrt ((1 + 0 * 1 * Real.sqrt (1 / 1)) / 1 : ℝ) = 1 := by norm_num
  have ha : Real.sqrt (1 / 1 : ℝ) = 1 := by norm_num
  rw [hb, ha, one_mul] at hBulk
  have hKnown : HasDerivAt (fun t => fisherTemporalMode 1 1 1 t 0 0) 1 0 := by
    simpa [fisherTemporalMode] using Real.hasDerivAt_exp (0 : ℝ)
  exact hBulk.unique hKnown

/-- With leakage `η = 3` the wall rate `b` solves `D_gb b² = s + η D a`: here `b = 2`. -/
example : Real.sqrt ((1 + 3 * 1 * Real.sqrt (1 / 1)) / 1 : ℝ) = 2 := by
  rw [show ((1 + 3 * 1 * Real.sqrt (1 / 1)) / 1 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)
