import Mathlib

/-!
# Absorbing nearest-neighbor dynamics in a fixed tube (extends PS-11)

The mean absorption time of a symmetric nearest-neighbor walk with mean
holding time δ obeys a discrete Poisson equation on the interior of a finite
interval, with zero values at the two absorbing ends. We take this
first-step recurrence as the stochastic-model input and prove existence and
uniqueness of its solution. At the midpoint of a tube with N steps to either
end, Rouse holding time proportional to N gives cubic disengagement time.
This setting omits tube motion and contour-length fluctuations.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- First-step equation for the mean absorption time on the sites 0 through m. -/
def IsTubeExitMean (m : ℕ) (δ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ u m = 0 ∧
    ∀ k : ℕ, k + 2 ≤ m → u (k + 2) = 2 * u (k + 1) - u k - 2 * δ

/-- The unique interior solution is the quadratic δ i (m-i). -/
theorem tubeExitMean_iff (m : ℕ) (hm : 0 < m) (δ : ℝ) (u : ℕ → ℝ) :
    IsTubeExitMean m δ u ↔
      ∀ i : ℕ, i ≤ m → u i = δ * (i : ℝ) * ((m : ℝ) - i) := by
  sorry

/-- A midpoint start with step length a and Rouse mobility gives an exact cubic time. -/
theorem tubeExitMean_midpoint_rouse (N : ℕ) (hN : 0 < N)
    (a ζ θ : ℝ) (u : ℕ → ℝ)
    (hmean : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u) :
    u N = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 := by
  sorry

end Coelestis.SoftMatter
