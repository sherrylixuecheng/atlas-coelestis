import Lightlike.Spacetime.Minkowski
import Mathlib.Tactic

/-!
# Coordinate-speed bounds for proper time (SR-18)

Use units with light speed one. A continuously differentiable flat-spacetime worldline is
parameterized by an inertial observer's coordinate time. Integrating the pointwise clock rate
bounds yields proper-time bounds from the minimum and maximum squared spatial speeds.
For constant speed this gives time dilation, even if the spatial direction varies.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike
open scoped ContDiff

/-- Bounds on squared spatial speed give bounds on elapsed proper time. -/
theorem proper_time_speed_bounds {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b sMin sMax : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSpeed : ∀ t ∈ Icc a b, sMin ≤ spatialSq (deriv γ t) ∧ spatialSq (deriv γ t) ≤ sMax) :
    (b - a) * Real.sqrt (1 - sMax) ≤ properTime γ a b ∧
      properTime γ a b ≤ (b - a) * Real.sqrt (1 - sMin) := by
  sorry

/-- The usual time-dilation factor applies to every coordinate-time curve of constant speed. -/
theorem proper_time_constant_speed {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b speedSq : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSpeed : ∀ t ∈ Icc a b, spatialSq (deriv γ t) = speedSq) :
    properTime γ a b = (b - a) / (Real.sqrt (1 - speedSq))⁻¹ := by
  sorry

end Coelestis.SpecialRelativity
