import CoelestisStatements.Astrophysics.BondiMonatomicUniformLimit
import CoelestisStatements.Astrophysics.BondiPolytropicClassicalGlobal

/-!
# AC-16 · Uniform convergence of the monatomic Bondi radial derivatives

On a compact positive-radius interval, uniform convergence of the fields
and the strict endpoint subsonic inequality control the denominator of
the wind equation. The wind equation determines the inward speed derivative
and differentiated mass conservation determines the density derivative.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The radial derivatives given by the subsonic wind and mass equations. -/
noncomputable def bondiSubsonicFieldDerivatives (p : BondiPhysicalParameters)
    (γ r d u : ℝ) : ℝ × ℝ :=
  let a := bondiSoundSq γ p.c p.ρinf d
  let du := u * (2 * a * r - p.G * p.M) / (r ^ 2 * (u ^ 2 - a))
  (-d * (2 / r + du / u), du)

/-- At the monatomic endpoint the radial density and speed derivatives
converge uniformly on every closed interval bounded away from zero. -/
theorem bondi_radial_derivatives_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
      (fun r => (deriv ρ₀ r, deriv v₀ r)) (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  sorry

end Coelestis.Astrophysics
