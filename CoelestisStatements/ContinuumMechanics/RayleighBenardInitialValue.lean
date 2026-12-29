import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicStability
import CoelestisStatements.ContinuumMechanics.RayleighBenardVerticalCompleteness

/-!
# FL-20 · Sine-mode initial-value flow and uniqueness of separated profiles

For a single horizontal wavenumber `k`, let `q = k² + (nπ)²`. The sine amplitudes
of the vertical velocity and temperature evolve by a constant two-component system.
Its matrix exponential supplies the mode with arbitrary prescribed initial amplitudes.
An energy estimate retains the damping proportional to `q`, independently of the
vertical mode index. Completeness of the vertical sine modes then proves uniqueness of
the classical separated evolution on the plate interval from its initial profiles.
-/

set_option autoImplicit false

open Set

namespace Coelestis.ContinuumMechanics

/-- Global temporal evolution of a single positive vertical sine mode. -/
theorem rayleigh_benard_sine_ivp (k Pr Ra W₀ T₀ : ℝ) (n : ℕ) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    ∃ W T : ℝ → ℝ, W 0 = W₀ ∧ T 0 = T₀ ∧
      ∀ t : ℝ,
        HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
        HasDerivAt T (W t - q * T t) t := by
  sorry

/-- A spectral damping estimate usable for summing arbitrary vertical initial data. -/
theorem rayleigh_benard_sine_energy_bound (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (n : ℕ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hODE : ∀ t > 0,
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
      HasDerivAt T (W t - q * T t) t) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    ∀ t ≥ 0, W t ^ 2 + T t ^ 2 ≤
      (W 0 ^ 2 + T 0 ^ 2) * Real.exp ((1 + |Pr * Ra| - 2 * min Pr 1 * q) * t) := by
  sorry

/-- The initial velocity and temperature determine the classical separated evolution
on the physical plate interval for all nonnegative times. -/
theorem rayleigh_benard_classical_initial_unique (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₁ θ₁ wDot₁ θDot₁ w₂ θ₂ wDot₂ θDot₂ : ℝ → ℝ → ℝ)
    (h₁ : RayleighBenardClassicalEvolution k Pr Ra w₁ θ₁ wDot₁ θDot₁)
    (h₂ : RayleighBenardClassicalEvolution k Pr Ra w₂ θ₂ wDot₂ θDot₂)
    (hwInit : ∀ z ∈ Icc (0 : ℝ) 1, w₁ 0 z = w₂ 0 z)
    (hθInit : ∀ z ∈ Icc (0 : ℝ) 1, θ₁ 0 z = θ₂ 0 z) :
    ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, w₁ t z = w₂ t z ∧ θ₁ t z = θ₂ t z := by
  sorry

end Coelestis.ContinuumMechanics
