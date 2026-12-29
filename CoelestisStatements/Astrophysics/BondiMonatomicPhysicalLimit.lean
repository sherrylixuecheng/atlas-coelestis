import CoelestisStatements.Astrophysics.BondiMonatomicNormalizedLimit
import CoelestisStatements.Astrophysics.BondiMonatomicClassicalGlobal
import CoelestisStatements.Astrophysics.BondiMonatomicPhysicalUniqueness
import CoelestisStatements.Astrophysics.BondiPolytropicPositiveAxisUniqueness

/-!
# AC-16 · Physical convergence at the monatomic endpoint

At each fixed positive radius, a family of selected critical polytropic
flows converges in density and inward speed to a critical monatomic
flow with the same ambient parameters. The sonic radius tends to zero,
so the fixed radius eventually belongs to the exterior branch.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- At every fixed positive physical radius the selected critical flows
converge in density and inward speed as γ tends to 5/3 from below. -/
theorem bondi_physical_fields_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun γ => ρ γ r) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (ρ₀ r)) ∧
      Tendsto (fun γ => v γ r) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (v₀ r)) := by
  sorry

end Coelestis.Astrophysics
