import CoelestisStatements.Astrophysics.BondiMonatomicDerivativeLimit
import CoelestisStatements.Astrophysics.BondiMonatomicGlobalLimit
import CoelestisStatements.Astrophysics.BondiMonatomicInnerAsymptoticsAssembly

/-!
# AC-50 · Weighted convergence of critical Bondi radial derivatives

For steady spherical Newtonian flow near the monatomic endpoint, the selected
critical profiles have bounded logarithmic slopes through the moving sonic
radius. Normalize each Bernoulli factor as a binary relative entropy to bound
the Mach slope, then use the reconstructed density and mass conservation to
bound the physical field slopes. The inner coefficients, compact derivative
limit and common far-field bounds give weighted convergence on all positive radii.

Catalogue id AC-50. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The normalized critical Mach profile has a bounded logarithmic
radial slope, uniformly in the exponent and over all positive radii. -/
theorem bondi_polytropic_mach_logSlope_bound (γ : ℝ) (hγ : 3 / 2 ≤ γ) (hTop : γ < 5 / 3)
    (m : ℝ → ℝ) (hm : ∀ x > 0, IsBondiPolytropicProfileAt γ x (m x))
    (x : ℝ) (hx : 0 < x) :
    |x * deriv m x / m x| ≤ 5 := by
  sorry

/-- The physical logarithmic slopes of density and inward speed are
uniformly bounded on the critical branches near the monatomic endpoint. -/
theorem bondi_polytropic_critical_field_deriv_bound (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 3 / 2 ≤ γ) (hTop : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) (r : ℝ) (hr : 0 < r) :
    |r * deriv ρ r| ≤ 10 * ρ r ∧ |r * deriv v r| ≤ 10 * v r := by
  sorry

/-- Critical Bondi density and speed derivatives converge uniformly over all
positive radii with truncated powers strictly above 5/2 and 3/2 respectively. -/
theorem bondi_radial_derivatives_uniform_weighted_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (s t : ℝ) (hs : 5 / 2 < s) (ht : 3 / 2 < t) :
    TendstoUniformlyOn
      (fun γ r => ((min r 1) ^ s * deriv (ρ γ) r, (min r 1) ^ t * deriv (v γ) r))
      (fun r => ((min r 1) ^ s * deriv ρ₀ r, (min r 1) ^ t * deriv v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ioi 0) := by
  sorry

end Coelestis.Astrophysics
