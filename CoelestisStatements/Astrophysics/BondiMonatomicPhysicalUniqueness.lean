import CoelestisStatements.Astrophysics.BondiMonatomicEndpoint
import CoelestisStatements.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Physical uniqueness of the monatomic critical Bondi flow

Positive differentiable fields at γ = 5/3 with the critical flux and the
specified ambient state must be strictly subsonic at every positive radius.
The steady integrals recover the unique normalized subsonic root, which
determines density and inward speed. The comparison is on positive radii.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Positive classical monatomic fields with the critical flux and the
prescribed density and rest state at infinity. -/
def IsBondiMonatomicCriticalFlow (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
    (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
    (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r =
      Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) ∧
    (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)

/-- Any two positive classical monatomic flows with the critical flux and
the same ambient parameters have the same fields at every positive radius. -/
theorem bondi_monatomic_critical_positive_axis_unique (p : BondiPhysicalParameters)
    (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiMonatomicCriticalFlow p ρ₁ v₁)
    (h₂ : IsBondiMonatomicCriticalFlow p ρ₂ v₂) :
    EqOn ρ₁ ρ₂ (Ioi 0) ∧ EqOn v₁ v₂ (Ioi 0) := by
  sorry

end Coelestis.Astrophysics
