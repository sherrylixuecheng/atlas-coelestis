import CoelestisStatements.Astrophysics.BondiMonatomicUniformLimit

/-!
# AC-48 · Global radial estimates for the monatomic Bondi limit

For Newtonian spherical critical inflow, the density and inward speed
approach the common ambient state in the far field uniformly for
polytropic indices approaching 5/3 from below. Subsonicity and Bernoulli's
equation bound the density away from zero in the far field. The conserved
flux then bounds the speed by an inverse-square law, and Bernoulli's
equation traps the density near the ambient value.

The compact-interval convergence consequently extends to every positive
exterior half-line. At the singular origin, Bernoulli bounds both fields
after multiplication by powers slightly stronger than the natural inner
scales. Taking the weights to be one above radius one yields uniform
weighted convergence on the entire positive axis.
Catalogue id: AC-48 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- At every prescribed tolerance, a common far-field radius works for
the monatomic endpoint and all sufficiently near-monatomic critical flows. -/
theorem bondi_physical_fields_uniform_far_field (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, (∀ r ≥ R, dist (ρ₀ r, v₀ r) (p.ρinf, 0) < ε) ∧
      ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ r ≥ R, dist (ρ γ r, v γ r) (p.ρinf, 0) < ε := by
  sorry

/-- The unweighted fields converge uniformly on every exterior half-line
with strictly positive lower endpoint. -/
theorem bondi_physical_fields_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (ρ γ r, v γ r)) (fun r => (ρ₀ r, v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
  sorry

/-- The critical fields converge uniformly on all positive radii when
density and inward speed carry truncated powers strictly above 3/2 and 1/2. -/
theorem bondi_physical_fields_uniform_weighted_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (s t : ℝ) (hs : 3 / 2 < s) (ht : 1 / 2 < t) :
    TendstoUniformlyOn
      (fun γ r => ((min r 1) ^ s * ρ γ r, (min r 1) ^ t * v γ r))
      (fun r => ((min r 1) ^ s * ρ₀ r, (min r 1) ^ t * v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ioi 0) := by
  sorry

end Coelestis.Astrophysics
