import CoelestisStatements.Astrophysics.BondiMonatomicEndpoint
import CoelestisStatements.Astrophysics.BondiPolytropicLambdaLimits
import Mathlib.Topology.Compactness.Compact

/-!
# AC-16 · Fixed-radius convergence to the monatomic Bondi branch

Use the fixed Bondi radius scale rather than the varying sonic radius.
Eliminating the speed by conservation of critical mass flux gives a density
equation continuous even at zero density in the monatomic limit. The
positive flux excludes zero as a cluster point; subsonicity selects the
unique monatomic root.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The normalized density equation after elimination of the inward speed.
Here x = rc∞²/(GM), k = λ/x², and y = ρ/ρ∞. Its final inequality
expresses that the speed is at most the sound speed. -/
def IsBondiNormalizedExteriorDensity (x γ k y : ℝ) : Prop :=
  0 < y ∧
    k ^ 2 / 2 + y ^ (γ + 1) / (γ - 1) = (1 / (γ - 1) + 1 / x) * y ^ 2 ∧
    k ^ 2 ≤ y ^ (γ + 1)

/-- At fixed positive normalized radius, the exterior densities converge
to the density of any positive monatomic subsonic solution of the critical
normalized equations. -/
theorem bondi_normalized_density_tendsto_monatomic (x : ℝ) (hx : 0 < x)
    (y : ℝ → ℝ) (y₀ : ℝ)
    (hExterior : ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ),
      IsBondiNormalizedExteriorDensity x γ (bondiPolytropicLambda γ / x ^ 2) (y γ))
    (hMonatomic : IsBondiNormalizedExteriorDensity x (5 / 3) ((1 / 4) / x ^ 2) y₀) :
    Tendsto y (𝓝[<] (5 / 3 : ℝ)) (𝓝 y₀) := by
  sorry

end Coelestis.Astrophysics
