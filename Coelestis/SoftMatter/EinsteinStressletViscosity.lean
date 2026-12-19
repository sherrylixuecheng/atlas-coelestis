import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Stresslet reduction of Einstein viscosity (PS-17)

Assume the isolated no-slip sphere stresslet coefficient 20πa³η₀/3
multiplying the imposed strain rate and volume averaging at number density n.
The isolated contributions are added to the solvent stress. Differentiation
at zero particle volume fraction gives the reduced viscosity slope. The
single-sphere Stokes boundary-value problem and interaction error are outside
this result.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The dilute stress coefficient implies the Einstein viscosity slope. -/
theorem einstein_stresslet_viscosity (a baseline rate : ℝ)
    (hRadius : 0 < a) (hRate : rate ≠ 0) :
    let particleVolume := 4 * Real.pi * a ^ 3 / 3
    let viscosity := fun fraction : ℝ =>
      (2 * baseline * rate + (fraction / particleVolume) *
        (20 * Real.pi * a ^ 3 * baseline / 3 * rate)) / (2 * rate)
    HasDerivAt viscosity (5 * baseline / 2) 0 := by
  dsimp
  have hVolume : 4 * Real.pi * a ^ 3 / 3 ≠ 0 := ne_of_gt (by positivity)
  have hFormula : (fun fraction : ℝ =>
      (2 * baseline * rate + (fraction / (4 * Real.pi * a ^ 3 / 3)) *
        (20 * Real.pi * a ^ 3 * baseline / 3 * rate)) / (2 * rate)) =
      fun fraction => baseline + (5 * baseline / 2) * fraction := by
    funext fraction
    field_simp [hVolume, hRadius.ne', Real.pi_ne_zero, hRate]
    ring
  rw [hFormula]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (5 * baseline / 2)).const_add baseline)

end Coelestis.SoftMatter
