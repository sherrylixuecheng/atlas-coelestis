import CoelestisStatements.Astrophysics.BondiPolytropicPositiveAxisUniqueness
import CoelestisStatements.Astrophysics.BondiMonatomicPhysicalUniqueness
import CoelestisStatements.Astrophysics.BondiPolytropicLambdaLimits

/-!
# AC-54 · Sharp inner weight obstruction for critical Bondi convergence

For selected steady spherical Newtonian flows with common point-mass and ambient
parameters, the submonatomic free-fall speed coefficient is twice the critical
monatomic value. The density coefficients follow from the conserved flux, whose
dimensionless factor tends to one quarter. The different coefficients force
uniform errors at arbitrarily small radii, also for the first derivatives by
the mean value theorem on intervals [r, 2r].
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Inner speed and density coefficients of selected critical polytropic flow
for a fixed exponent strictly below the monatomic endpoint. -/
theorem bondi_polytropic_critical_inner_physical_coefficients (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) :
    Tendsto (fun r => r ^ (3 / 2 : ℝ) * ρ r) (𝓝[>] 0)
      (𝓝 (bondiPolytropicLambda γ * (p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) /
        Real.sqrt (2 * p.G * p.M))) ∧
    Tendsto (fun r => r ^ (1 / 2 : ℝ) * v r) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * p.G * p.M))) := by
  sorry

/-- A common positive error persists at arbitrarily small radii for both fields,
even for exponents arbitrarily close to the endpoint. -/
theorem bondi_physical_fields_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      ∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |ρ γ r - ρ₀ r| ∧
        ε < (min r 1) ^ (1 / 2 : ℝ) * |v γ r - v₀ r| := by
  sorry

/-- Each first derivative has an error bounded away from zero at arbitrarily
small radii under its borderline power weight. -/
theorem bondi_radial_derivatives_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (ρ γ) r - deriv ρ₀ r|) ∧
      (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |deriv (v γ) r - deriv v₀ r|) := by
  sorry

end Coelestis.Astrophysics
