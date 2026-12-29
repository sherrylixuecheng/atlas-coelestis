import CoelestisStatements.Astrophysics.BondiPhysicalFields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# AC-45 · Inner free-fall asymptotics of isothermal Bondi accretion

For the selected steady spherical isothermal branch, the normalized Mach profile
has a positive supersonic inner root. The dimensionless Bernoulli relation bounds
its squared Mach number by a multiple of the inverse radius, so the logarithmic
terms become negligible on that scale. The same relation identifies the first
logarithmic correction to the squared Mach number. Physical mass conservation
then determines the density coefficient from the free-fall speed.
This is a positive-radius Newtonian point-mass limit.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- At a small fraction of the sonic radius, Mach has the free-fall coefficient two. -/
theorem bondi_isothermal_inner_mach (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun x : ℝ => Real.sqrt x * mach x) (𝓝[>] 0) (𝓝 2) := by
  sorry

/-- After the inverse-radius and logarithmic terms, the inner squared Mach number
has a finite, explicitly normalized remainder. -/
theorem bondi_isothermal_inner_mach_log_correction (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun x : ℝ => mach x ^ 2 - 4 / x - 3 * Real.log x)
      (𝓝[>] 0) (𝓝 (2 * Real.log 2 - 3)) := by
  sorry

/-- The physical speed and density have the inner power laws fixed by gravity
and the conserved mass flux. -/
theorem bondi_isothermal_physical_inner_field (p : BondiPhysicalParameters) (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun r : ℝ => Real.sqrt r * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * p.G * p.M))) ∧
    Tendsto (fun r : ℝ => r * Real.sqrt r * bondiDensity p (r / p.sonicRadius) (mach (r / p.sonicRadius))) (𝓝[>] 0)
      (𝓝 (p.massFlux / (4 * Real.pi * Real.sqrt (2 * p.G * p.M)))) := by
  sorry

end Coelestis.Astrophysics
