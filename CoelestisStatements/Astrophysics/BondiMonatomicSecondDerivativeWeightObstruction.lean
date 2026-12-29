import CoelestisStatements.Astrophysics.BondiMonatomicCriticalWeightObstruction

/-!
# AC-58 · Borderline weights for the second radial derivatives of Bondi inflow

Consider the selected critical steady spherical Newtonian inflows with common point-mass
and ambient parameters and polytropic exponents approaching 5/3 from below. At each fixed
submonatomic exponent the flow is strictly supersonic on a positive-radius interval
adjoining the origin. The selected monatomic flow is strictly subsonic there. The wind
and mass equations give twice differentiable fields off the sonic locus. A comparison
with an inverse-power barrier turns a small weighted second derivative error into a small
weighted first derivative error, contradicting the AC-54 inner free-fall obstruction.

The witnesses can be taken arbitrarily close to the origin, for density and speed
separately. No derivatives at the origin or at the sonic point are needed.
Catalogue candidate AC-58. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- One positive error persists at arbitrarily small radii for both second radial
derivatives, weighted by powers 7/2 for density and 5/2 for inward speed. Each
witness has actual second derivatives in both flows for the field in question. -/
theorem bondi_second_radial_derivatives_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (ρ γ)) r ∧ DifferentiableAt ℝ (deriv ρ₀) r ∧
        ε < (min r 1) ^ (7 / 2 : ℝ) * |deriv (deriv (ρ γ)) r - deriv (deriv ρ₀) r|) ∧
      (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (v γ)) r ∧ DifferentiableAt ℝ (deriv v₀) r ∧
        ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (deriv (v γ)) r - deriv (deriv v₀) r|) := by
  sorry

end Coelestis.Astrophysics
