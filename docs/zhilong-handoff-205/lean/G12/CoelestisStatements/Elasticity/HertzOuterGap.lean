import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith

/-!
# EA-22 · Positive gap outside the Hertz contact disk

Theory: a rigid-equivalent sphere of radius `R` pressed on a half-space of effective modulus `E`
with contact radius `a`. Outside the disk (`r > a`) the surface displacement of the pressure
`p₀ √(1 - r²/a²)` is
`u(r) = p₀/(2 a E) ((2a² - r²) arcsin(a/r) + a √(r² - a²))`.
This closed form is a definition here; its derivation from the Boussinesq integral is given on
paper in the handoff note and is not part of this file.

Result: for the Hertz values `p₀ = 2 a E/(π R)` and `δ = a²/R`, the displaced surface stays clear
of the sphere, `δ - r²/(2R) < u(r)` for every `r > a`, with an explicit gap.

Proof idea: put `t = arccos(a/r) ∈ (0, π/2)`. The gap is
`r²/(πR) (t (sin² t - cos² t) + sin t cos t)`
and `sin t > t cos t` because `t < tan t`.
Catalogue id: EA-22. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Surface displacement of the semi-ellipsoidal pressure outside its disk. -/
noncomputable def hertzOuterDisplacement (p₀ E a r : ℝ) : ℝ :=
  p₀ / (2 * a * E) * ((2 * a ^ 2 - r ^ 2) * Real.arcsin (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2))

/-- The trigonometric core of the gap inequality. -/
theorem hertz_gap_angle_pos {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi / 2) :
    0 < t * (Real.sin t ^ 2 - Real.cos t ^ 2) + Real.sin t * Real.cos t := by
  sorry

/-- `(r² - 2a²) arccos(a/r) + a √(r² - a²)` is positive outside the disk. -/
theorem hertz_gap_core_pos {a r : ℝ} (ha : 0 < a) (har : a < r) :
    0 < (r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2) := by
  sorry

/-- Explicit outside gap at the Hertz pressure and approach. -/
theorem hertz_outer_gap_eq {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a) :
    hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r - (a ^ 2 / R - r ^ 2 / (2 * R)) =
      ((r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2)) /
        (Real.pi * R) := by
  sorry

/-- **Outside gap inequality.** The bodies do not interpenetrate outside the contact disk. -/
theorem hertz_no_contact_outside {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a)
    (har : a < r) :
    a ^ 2 / R - r ^ 2 / (2 * R) <
      hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r := by
  sorry

end Coelestis.Elasticity
