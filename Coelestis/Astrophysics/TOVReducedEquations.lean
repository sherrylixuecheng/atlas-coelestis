import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tolman–Oppenheimer–Volkoff pressure equation (AC-10)

Use areal radius and units G = c = 1 in a static spherically symmetric perfect fluid.
Take mass balance, the radial Einstein equation in solved-multiplier form, and local
stress-energy conservation as explicit hypotheses. Eliminate the derivative of the
log lapse to obtain the pressure equation while retaining mass balance.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- Local TOV system from the reduced Einstein and conservation equations. -/
theorem tov_of_radial_einstein_and_conservation
    (mass pressure : ℝ → ℝ) {r density lapseSlope : ℝ}
    (hRadius : 0 < r) (hHorizonless : 2 * mass r < r)
    (hMass : HasDerivAt mass (4 * Real.pi * r ^ 2 * density) r)
    (hRadialEinstein :
      r * (r - 2 * mass r) * lapseSlope = mass r + 4 * Real.pi * r ^ 3 * pressure r)
    (hConservation : HasDerivAt pressure (-(density + pressure r) * lapseSlope) r) :
    HasDerivAt mass (4 * Real.pi * r ^ 2 * density) r ∧
      HasDerivAt pressure
        (-(density + pressure r) * (mass r + 4 * Real.pi * r ^ 3 * pressure r) /
          (r * (r - 2 * mass r))) r := by
  have hFactor : r * (r - 2 * mass r) ≠ 0 :=
    mul_ne_zero hRadius.ne' (sub_pos.mpr hHorizonless).ne'
  refine ⟨hMass, hConservation.congr_deriv ?_⟩
  rw [← hRadialEinstein]
  field_simp

end Coelestis.Astrophysics
