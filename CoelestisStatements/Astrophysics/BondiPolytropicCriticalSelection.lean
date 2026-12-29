import CoelestisStatements.Astrophysics.BondiPolytropicPositiveAxisUniqueness
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · Selection of the critical polytropic Bondi flow

For a positive differentiable Newtonian flow with (1 < γ < 5/3), a
supersonic point and the ambient state at infinity enforce the critical
mass flux and the signs on either side of the sonic radius. The intermediate
value theorem gives a sonic point, and the local sonic relations fix the radius
of every such point. The degenerate endpoint (γ = 5/3) is outside this result.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- A positive differentiable polytropic flow with a supersonic point and the
prescribed ambient limit obeys the critical flux and selects the accretion branch. -/
theorem bondi_polytropic_critical_of_supersonic (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (Mdot : ℝ) (ρ v : ℝ → ℝ)
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
      p.G * p.M / r = p.c ^ 2 / (γ - 1))
    (hDensityInf : Tendsto ρ atTop (𝓝 p.ρinf)) (hSpeedInf : Tendsto v atTop (𝓝 0))
    (hSupersonic : ∃ r > 0, bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) :
    let b := 2 / (5 - 3 * γ)
    Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
      p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 ∧ IsBondiPolytropicCriticalFlow p γ ρ v := by
  sorry

end Coelestis.Astrophysics
