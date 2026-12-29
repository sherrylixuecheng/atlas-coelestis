import CoelestisStatements.Astrophysics.BondiMonatomicSecondDerivativeLimit
import CoelestisStatements.Astrophysics.BondiMonatomicGlobalLimit

/-!
# AC-57 · Exterior uniform convergence of monatomic Bondi second radial derivatives

Fix the Newtonian point-mass and ambient parameters and the selected critical steady
spherical polytropic and monatomic flows. As γ tends to 5/3 from below, the actual
second radial derivatives of density and inward speed converge uniformly on every
exterior half-line with positive lower radius. In inverse radius the subsonic
second derivative expressions extend to zero at the ambient state, so the common
far-field limit complements compact-interval convergence. The origin and convergence
through the sonic region are outside this scope.
Catalogue id AC-57. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The second radial derivatives of both selected critical Bondi fields converge uniformly
to the monatomic second radial derivatives on every positive exterior half-line. -/
theorem bondi_second_radial_derivatives_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r))
      (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r)) (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
  sorry

end Coelestis.Astrophysics
