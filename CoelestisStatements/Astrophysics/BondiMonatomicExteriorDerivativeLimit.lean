import CoelestisStatements.Astrophysics.BondiMonatomicDerivativeLimit
import CoelestisStatements.Astrophysics.BondiMonatomicGlobalLimit

/-!
# AC-51 · Exterior uniform convergence of monatomic Bondi radial derivatives

For fixed Newtonian point-mass and ambient parameters, the selected
steady spherical critical polytropic density and inward-speed derivatives
converge uniformly to the monatomic derivatives as γ tends to 5/3 from below,
on every exterior half-line with positive lower radius. The common ambient
limit gives a nonzero wind denominator at infinity. In inverse radius,
the derivative formulas both vanish there, giving a common tail to pair
with compact-interval convergence. The singular origin is excluded.

Catalogue id AC-51 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Uniform convergence of both first radial derivatives on every positive exterior half-line. -/
theorem bondi_radial_derivatives_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
      (fun r => (deriv ρ₀ r, deriv v₀ r)) (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
  sorry

end Coelestis.Astrophysics
