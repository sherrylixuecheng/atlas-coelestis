import CoelestisStatements.Astrophysics.BondiMonatomicPhysicalLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# AC-16 · Uniform convergence to the monatomic Bondi fields

On any closed interval of positive radii, the selected critical polytropic
fields converge uniformly to the critical monatomic density and speed.
Subsonic Bernoulli roots are strictly ordered by density, and strict
subsonicity of the endpoint supplies local bounds uniform in radius.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The critical physical density and inward speed converge uniformly on
each closed interval bounded away from zero. -/
theorem bondi_physical_fields_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (ρ γ r, v γ r)) (fun r => (ρ₀ r, v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  sorry

end Coelestis.Astrophysics
