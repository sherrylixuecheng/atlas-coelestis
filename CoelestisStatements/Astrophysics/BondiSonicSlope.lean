import CoelestisStatements.Astrophysics.BondiIsothermalGlobalBranch
import Mathlib

/-!
# AC-16 · The transonic slope of the isothermal Bondi branch

Radius and Mach number are normalized at the critical point. The two
Bernoulli potentials have equal quadratic leading terms there. A global
logarithmic bound first forces the selected roots to approach one. The
ratio of quadratic remainders then determines the magnitude of the
slope, and inward acceleration fixes the negative sign. No regularity
of the selected root is assumed. This is the isothermal case only.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.Astrophysics

theorem bondi_potential_quadratic (f u : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f ((x-1) * u x) x)
    (hu : ContinuousAt u 1) :
    Tendsto (fun x => (f x - f 1) / (x-1)^2) (𝓝[≠] 1) (𝓝 (u 1 / 2)) := by
  sorry

theorem bondi_sonic_quadratic (f u : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f ((x-1) * u x) x)
    (hu : ContinuousAt u 1) (h₁ : u 1 = 2) :
    Tendsto (fun x => (f x - f 1) / (x-1)^2) (𝓝[≠] 1) (𝓝 1) := by
  sorry

theorem bondi_isothermal_sonic_derivative (M : ℝ → ℝ)
    (hM : ∀ x, 0 < x → IsBondiIsothermalMach x (M x)) :
    HasDerivAt M (-1) 1 := by
  sorry

end Coelestis.Astrophysics
