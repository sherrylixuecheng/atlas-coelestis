import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Symmetric cold two-stream instability (PL-21)

Two equal-density cold electron beams with velocities ±v and an immobile neutralizing
ion background. The longitudinal electrostatic Fourier equations, with a nonzero
electric field normalized to one, give two density responses and the Poisson closure.
Off the Doppler poles, eliminating the amplitudes gives the dispersion polynomial.
Its roots in ω² are real, and the lower root is negative exactly in the unstable band.
Here p is the squared plasma frequency of **one** beam and a = k v. No kinetic or
unequal-density model is asserted.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The normalized cold-beam response and the Poisson closure reduce to one quartic. -/
theorem coldTwoStream_dispersion (ω a p : ℂ) (hminus : ω - a ≠ 0) (hplus : ω + a ≠ 0) :
    (∃ u v : ℂ, (ω - a)^2 * u = p ∧ (ω + a)^2 * v = p ∧ u + v = 1) ↔
      (ω^2 - a^2)^2 = 2 * p * (ω^2 + a^2) := by
  sorry

/-- A growing Fourier mode exists precisely when 0 < |k v|² < 2p. -/
theorem coldTwoStream_growing_iff (a p : ℝ) (hp : 0 < p) :
    (∃ ω : ℂ, 0 < ω.im ∧ ω - (a : ℂ) ≠ 0 ∧ ω + (a : ℂ) ≠ 0 ∧
      (ω^2 - (a : ℂ)^2)^2 = 2 * (p : ℂ) * (ω^2 + (a : ℂ)^2)) ↔
      0 < a^2 ∧ a^2 < 2 * p := by
  sorry

end Coelestis.Plasma
