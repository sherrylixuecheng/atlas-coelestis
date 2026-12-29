import CoelestisStatements.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · The far field of the selected isothermal Bondi branch

For the existing positive transonic Mach profile, the outer root is subsonic
and satisfies the dimensionless Bernoulli relation. Exponentiating that
relation gives an exact expression for radius squared times Mach number.
The subsonic bound makes Mach tend to zero and fixes the limit of its
radius-squared rescaling. The physical reconstruction then gives the ambient
density, vanishing inflow speed and the leading inverse-square speed from
mass conservation. The scope is the selected steady spherical isothermal
branch with positive gravitational constant, central mass, sound speed and
ambient density. Polytropic far-field matching and physical-field regularity
away from the sonic point are separate questions.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The normalized Bernoulli relation determines the rescaled Mach number exactly. -/
theorem bondi_isothermal_radiusSq_mul_mach {x w : ℝ} (hx : 0 < x)
    (h : IsBondiIsothermalMach x w) :
    x ^ 2 * w = Real.exp (3 / 2 + w ^ 2 / 2 - 2 / x) := by
  sorry

/-- Far from the accretor, the selected Mach number decays as
`exp (3 / 2)` times the inverse square of normalized radius. -/
theorem bondi_isothermal_far_mach :
    Tendsto bondiMachProfile atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x ^ 2 * bondiMachProfile x) atTop (𝓝 (Real.exp (3 / 2))) := by
  sorry

/-- The reconstructed fields approach the ambient density and zero speed,
with the leading speed coefficient determined by the conserved accretion rate. -/
theorem bondi_isothermal_physical_far_field (p : BondiPhysicalParameters) :
    Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf) ∧
      Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => r ^ 2 * bondiPhysicalVelocity p r) atTop
        (𝓝 (p.massFlux / (4 * Real.pi * p.ρinf))) := by
  sorry

end Coelestis.Astrophysics
