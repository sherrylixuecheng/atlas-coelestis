import CoelestisStatements.Astrophysics.BondiMonatomicSubcriticalAssembly

/-!
# AC-16 · Calibrated monatomic Bondi density and speed at the inner endpoint

For steady spherical Newtonian monatomic inflow with `γ = 5/3`,
take actual classical density and inward speed on positive radii,
with the prescribed ambient state and exact mass and Bernoulli
equations. The calibrated inner Mach limit `m₀` is positive and
at most one. It determines both physical prefactors: the limits
of `(√r)³ρ` and `√r v` are `ρ∞A₀³` and `c∞m₀A₀`,
where `A₀=√(2GM/(c∞²(m₀²+3)))`. The normalized limiting flux
satisfies `Mdot (m₀²+3)² = 16 C m₀`.

The exact existence and uniqueness results for critical and
subcritical rates identify the Mach limit of an arbitrary flow in
this class. Multiply the actual Bernoulli equation by radius and
express it in the scaled density amplitude to obtain the prefactors.
Taking the limit of the actual mass equation gives the calibration.
At the critical rate the coefficients reduce to their Mach-one
values. No smoothness at the singular origin is asserted.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The calibrated limit of `√r (ρ/ρ∞)^(1/3)` at the inner endpoint. -/
noncomputable def bondiMonatomicInnerScale (p : BondiPhysicalParameters) (m : ℝ) : ℝ :=
  Real.sqrt (2 * p.G * p.M / (p.c ^ 2 * (m ^ 2 + 3)))

/-- The limiting Mach number, flux calibration and both physical
inner coefficients for any actual monatomic classical Bondi flow. -/
theorem bondi_monatomic_inner_asymptotics (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) ∧
      Mdot * (m₀ ^ 2 + 3) ^ 2 = 16 * bondiMonatomicCriticalFlux p * m₀ ∧
      Tendsto (fun r => (Real.sqrt r) ^ 3 * ρ r) (𝓝[>] (0 : ℝ))
        (𝓝 (p.ρinf * (bondiMonatomicInnerScale p m₀) ^ 3)) ∧
      Tendsto (fun r => Real.sqrt r * v r) (𝓝[>] (0 : ℝ))
        (𝓝 (p.c * m₀ * bondiMonatomicInnerScale p m₀))
 := by
  sorry

/-- At the critical rate both inner coefficients have their explicit
Mach-one values, derived from the actual classical fields. -/
theorem bondi_monatomic_critical_inner_asymptotics (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicCriticalFlow p ρ v) :
    Tendsto (fun r => (Real.sqrt r) ^ 3 * ρ r) (𝓝[>] (0 : ℝ))
      (𝓝 (p.ρinf * (Real.sqrt (p.G * p.M / (2 * p.c ^ 2))) ^ 3)) ∧
    Tendsto (fun r => Real.sqrt r * v r) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (p.G * p.M / 2)))
 := by
  sorry

end Coelestis.Astrophysics
