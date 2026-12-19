import PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans
import Mathlib.Tactic

/-!
# Relative errors of the blackbody approximations (AM-36)

Set the dimensionless frequency to `x = hν/(k_B T)`, with strictly positive frequency and
temperature. The relative Rayleigh–Jeans excess, measured against Rayleigh–Jeans radiance,
is at most `x` for `x ≤ 1`. The relative Wien shortfall measured against Planck radiance
is exactly `exp (-x)`. The exponential remainder bound gives the former, and cancellation
of the identical spectral prefactors gives the latter. Both estimates are per unit frequency.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- At dimensionless frequency at most one, the relative Rayleigh–Jeans excess is at most x. -/
theorem planck_rayleigh_jeans_relative_error (B : BlackBody) (c : SpeedOfLight)
    (kB : BoltzmannConstant) (ν : Frequency) (hν : 0 < ν.val) (hT : 0 < (B.T : ℝ))
    (hx : Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) ≤ 1) :
    0 ≤ 1 - B.spectralRadiance c kB ν / B.rayleighJeans c kB ν ∧
    1 - B.spectralRadiance c kB ν / B.rayleighJeans c kB ν ≤
      Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) := by
  sorry

/-- The Wien radiance shortfall, relative to Planck radiance, is exactly exp(-x). -/
theorem planck_wien_relative_error (B : BlackBody) (c : SpeedOfLight)
    (kB : BoltzmannConstant) (ν : Frequency) (hν : 0 < ν.val) (hT : 0 < (B.T : ℝ)) :
    let x := Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ))
    let wien := 2 * Constants.h * (ν.val : ℝ) ^ 3 / (c : ℝ) ^ 2 * Real.exp (-x)
    1 - wien / B.spectralRadiance c kB ν = Real.exp (-x) := by
  sorry

end Coelestis.AMOPhysics
