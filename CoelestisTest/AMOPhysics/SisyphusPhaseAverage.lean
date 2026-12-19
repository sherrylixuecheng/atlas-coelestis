import Coelestis.AMOPhysics.SisyphusPhaseAverage

open Coelestis.AMOPhysics

example :
    (∫ x in (0 : ℝ)..Real.pi, 4 * (Real.sin x) ^ 2) / Real.pi = 2 := by
  rw [intervalIntegral.integral_const_mul, sisyphus_continuous_phase_moments.1]
  field_simp [Real.pi_ne_zero]
  <;> ring
