import CoelestisStatements.ContinuumMechanics.RayleighBenard
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineProjection
import PDE.Analysis.Fourier.SineSeries.IntervalL2

/-!
# FL-20 · Exponential stability of free-free vertical profiles

At one horizontal wavenumber, the free-slip and isothermal plate problem
in its sine-projected linear formulation has a coupled system for the
vertical velocity and temperature coefficients. For nonnegative Rayleigh
number below the global neutral minimum and positive Prandtl number, a
single quadratic weight and decay exponent work for all vertical modes.
Sine Parseval sums the estimate in the full vertical L² norm. This is an
a priori bound for solutions of the projected initial-value problem.
Horizontal synthesis, existence, and nonlinear stability are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace Coelestis.ContinuumMechanics

/-- The free-free horizontally separated linear equations tested against each sine mode.
The plate conditions enter through the sine projection. -/
def RayleighBenardProjectedEvolution (k Pr Ra : ℝ) (w θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    let a := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
    let W := fun t => rayleighSineCoefficient n.succ (w t)
    let T := fun t => rayleighSineCoefficient n.succ (θ t)
    Continuous W ∧ Continuous T ∧ ∀ t > 0,
      HasDerivAt W (-(Pr * a) * W t + (Pr * Ra * k ^ 2 / a) * T t) t ∧
      HasDerivAt T (-a * T t + W t) t

/-- Parseval's identity for the unnormalized sine coefficients on the plate interval. -/
theorem rayleigh_vertical_sine_parseval (u : ℝ → ℝ)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    HasSum (fun n : ℕ => 2 * rayleighSineCoefficient n.succ u ^ 2)
      (∫ z in (0 : ℝ)..1, u z ^ 2) := by
  sorry

/-- Uniform exponential energy decay for the complete vertical profiles at fixed wavenumber. -/
theorem rayleigh_benard_profile_energy_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa₀ : 0 ≤ Ra) (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ : ℝ → ℝ → ℝ) (hEvol : RayleighBenardProjectedEvolution k Pr Ra w θ)
    (hw : ∀ t, MemLp (w t) 2 (volume.restrict (Ioc 0 1)))
    (hθ : ∀ t, MemLp (θ t) 2 (volume.restrict (Ioc 0 1))) :
    ∃ γ > 0, ∃ c > 0, ∀ t ≥ 0,
      (∫ z in (0 : ℝ)..1, w t z ^ 2) + γ * (∫ z in (0 : ℝ)..1, θ t z ^ 2) ≤
        ((∫ z in (0 : ℝ)..1, w 0 z ^ 2) + γ * (∫ z in (0 : ℝ)..1, θ 0 z ^ 2)) *
          Real.exp (-c * t) := by
  sorry

end Coelestis.ContinuumMechanics
