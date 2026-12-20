import Mathlib

/-!
# FL-07 · Pushforward of a vortex line by a differentiable flow

If the flow differential sends the initial vorticity to the vorticity
at time t, a parametrized integral curve of the initial vorticity is
carried to an integral curve at time t. The geometric conclusion also
holds for positive scalar multiples of the vorticity. A global Euler
flow and its vorticity Cauchy identity are required inputs.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

theorem vortex_line_pushforward
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → X) (L : X → X →L[ℝ] X) (ω₀ ω : X → X)
    (hΦ : ∀ x, HasFDerivAt Φ (L x) x)
    (hω : ∀ x, L x (ω₀ x) = ω (Φ x))
    (γ : ℝ → X) (ρ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (ρ s • ω₀ (γ s)) s) (s : ℝ) :
    HasDerivAt (Φ ∘ γ) (ρ s • ω (Φ (γ s))) s := by
  simpa only [map_smul, hω] using (hΦ (γ s)).comp_hasDerivAt s (hγ s)

end Coelestis.ContinuumMechanics
