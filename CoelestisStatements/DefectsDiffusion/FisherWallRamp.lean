import Mathlib

/-!
# Frozen wall leakage error for a linear concentration ramp (DD-09)

For the half-space diffusion memory law, an affine imposed wall
concentration C₀ + m t gives the Abel memory integral of its constant
derivative m. The frozen-wall estimate uses the instantaneous concentration
divided by √t. Evaluating the weakly singular integral shows exactly how
much leakage the frozen wall approximation loses for an increasing ramp
and gains for a decreasing ramp. The half-space memory law is supplied
as the flux model, with the common factor √(D/π) omitted.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- The classical Abel integral of a constant input on a positive time interval. -/
theorem fisher_abel_constant (t m : ℝ) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, m * (t - s) ^ (-(1 / 2 : ℝ))) = 2 * m * Real.sqrt t := by
  sorry

/-- Exact memory correction to the instantaneous frozen-wall leakage for an affine wall history. -/
theorem fisher_wall_ramp_freezing_error (t C₀ m : ℝ) (ht : 0 < t) :
    (C₀ / Real.sqrt t + (∫ s in (0 : ℝ)..t, m * (t - s) ^ (-(1 / 2 : ℝ)))) -
      (C₀ + m * t) / Real.sqrt t = m * Real.sqrt t := by
  sorry

end Coelestis.DefectsDiffusion
