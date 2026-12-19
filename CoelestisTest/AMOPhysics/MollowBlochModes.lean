import Coelestis.AMOPhysics.MollowBlochModes

/-! Tests for AM-22: a nonzero resonant drive and an underdamped mode with exact frequency. -/

namespace Coelestis.AMOPhysics.Test

open Matrix

/-- At Γ = Ω = 1, the steady-state quadrature is 2/3 and inversion is −1/3. -/
example : IsResonantBlochSteady 1 1 0 (2 / 3) (-1 / 3) := by
  norm_num [IsResonantBlochSteady]

/-- With Γ = 12 and Ω = 5 the underdamped frequency is exactly 4. -/
example : (((-9 : ℂ) + 4 * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    resonantBlochGenerator 12 5).det = 0 := by
  have h := resonant_bloch_modes 12 5 (by norm_num) (-9 + 4 * Complex.I)
  have hFreq : Real.sqrt ((5 : ℝ) ^ 2 - (12 / 4) ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - (12 / 4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, hFreq]
  right
  left
  push_cast
  ring

end Coelestis.AMOPhysics.Test
