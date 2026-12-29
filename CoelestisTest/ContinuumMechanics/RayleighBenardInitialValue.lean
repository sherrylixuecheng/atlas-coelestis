import Coelestis.ContinuumMechanics.RayleighBenardInitialValue

/-! Known initial amplitudes and the decoupled zero-Rayleigh velocity mode (FL-20). -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

example : ∃ W T : ℝ → ℝ, W 0 = 2 ∧ T 0 = 3 ∧
    ∀ t : ℝ, HasDerivAt W (-((1 + Real.pi ^ 2)) * W t) t ∧
      HasDerivAt T (W t - (1 + Real.pi ^ 2) * T t) t := by
  simpa using rayleigh_benard_sine_ivp 1 1 0 2 3 1

example (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (h : ∀ t > 0, HasDerivAt W (-((1 + Real.pi ^ 2)) * W t) t ∧
      HasDerivAt T (W t - (1 + Real.pi ^ 2) * T t) t) :
    ∀ t ≥ 0, W t ^ 2 + T t ^ 2 ≤
      (W 0 ^ 2 + T 0 ^ 2) * Real.exp ((1 - 2 * (1 + Real.pi ^ 2)) * t) := by
  simpa using rayleigh_benard_sine_energy_bound 1 1 0 one_pos 1 W T hW hT
    (by simpa using h)

end Coelestis.ContinuumMechanics
