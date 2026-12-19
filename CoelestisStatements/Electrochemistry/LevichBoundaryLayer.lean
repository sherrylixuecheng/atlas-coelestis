import Stoodfast.Chemistry.Levich
import Stoodfast.Physics.Kinetics.ForwardUniqueness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EC-26 · Levich concentration and wall gradient from convective diffusion

On the positive half-line the constant-diffusivity steady equation
`D C'' = −a z² C'` takes the prescribed near-wall quadratic velocity
`−a z²`. With `b = a/(3D)`, an integrating factor fixes `C'`, and a
primitive then fixes `C`. The bulk concentration fixes the wall gradient via
the half-line integral evaluated upstream. The von Kármán flow field and
higher-order boundary-layer corrections are outside this derivation.
-/
namespace Coelestis.Electrochemistry

open Real Filter MeasureTheory Set
open scoped Topology

/-- The concentration profile from the steady equation with `b=a/(3D)`. -/
theorem levich_profile_from_equation (b : ℝ) {C G : ℝ → ℝ}
    (hC : ∀ z, 0 ≤ z → HasDerivAt C (G z) z)
    (hG : ∀ z, 0 ≤ z → HasDerivAt G (-(3 * b) * z ^ 2 * G z) z) :
    ∀ z, 0 ≤ z →
      G z = G 0 * exp (-b * z ^ 3) ∧
      C z = C 0 + G 0 * ∫ t in (0 : ℝ)..z, exp (-b * t ^ 3) := by
  sorry

/-- The bulk-to-wall concentration difference normalizes the wall gradient. -/
theorem levich_wall_gradient {b Cbulk : ℝ} (hb : 0 < b) {C G : ℝ → ℝ}
    (hC : ∀ z, 0 ≤ z → HasDerivAt C (G z) z)
    (hG : ∀ z, 0 ≤ z → HasDerivAt G (-(3 * b) * z ^ 2 * G z) z)
    (hBulk : Tendsto C atTop (𝓝 Cbulk)) :
    G 0 = (Cbulk - C 0) / (∫ t in Ioi (0 : ℝ), exp (-b * t ^ 3)) := by
  sorry

end Coelestis.Electrochemistry
