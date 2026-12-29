import CoelestisStatements.Astrophysics.BondiPositiveRadiusRegularity
import CoelestisStatements.Astrophysics.BondiPolytropicFarField
import CoelestisStatements.Astrophysics.BondiPolytropic

/-!
# AC-16 · Polytropic reconstruction of the classical transonic branch

For a Newtonian point mass and 1 < γ < 5/3, the selected critical
normalized Mach profile yields positive differentiable physical density
and velocity at every positive radius. The reconstructed fields obey
mass conservation, the polytropic Bernoulli and wind equations, cross
the sound speed at the sonic radius, and match the prescribed ambient
density and zero velocity. Evaluating the conserved flux at the sonic
point determines the critical accretion coefficient.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- Classical steady radial fields for the selected polytropic branch. -/
theorem bondi_polytropic_classical_global_solution (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) :
    let b := 2 / (5 - 3 * γ)
    let rs := p.G * p.M / (2 * (b * p.c ^ 2))
    let coefficient := b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b
    let flux := 4 * Real.pi * coefficient * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
    ∃ ρ v : ℝ → ℝ,
      Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
      (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = flux) ∧
      (∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
        p.G * p.M / r = p.c ^ 2 / (γ - 1)) ∧
      (∀ r > 0, r ^ 2 * (v r ^ 2 - bondiSoundSq γ p.c p.ρinf (ρ r)) * deriv v r =
        v r * (2 * bondiSoundSq γ p.c p.ρinf (ρ r) * r - p.G * p.M)) ∧
      (∀ r > 0, r < rs → bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) ∧
      v rs ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ rs) ∧
      (∀ r > rs, v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) := by
  sorry

end Coelestis.Astrophysics
