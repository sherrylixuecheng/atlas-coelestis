import CoelestisStatements.Astrophysics.BondiPolytropicClassicalGlobal

/-!
# AC-16 · Positive-radius uniqueness for selected polytropic Bondi flows

At the critical flux and for 1 < γ < 5/3, mass conservation and Bernoulli
recover the selected Mach relation from the physical fields. The unique
Mach root fixes density and inward speed at every positive radius.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- A positive field pair on the selected critical polytropic branch. -/
def IsBondiPolytropicCriticalFlow (p : BondiPhysicalParameters) (γ : ℝ) (ρ v : ℝ → ℝ) : Prop :=
  let b := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let flux := 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
    p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  (∀ r > 0, 0 < ρ r ∧ 0 < v r) ∧
  (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = flux) ∧
  (∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
      p.G * p.M / r = p.c ^ 2 / (γ - 1)) ∧
  (∀ r > 0, r < rs → bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) ∧
  v rs ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ rs) ∧
  (∀ r > rs, v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r))

/-- Physical density and inward speed are unique on the positive radius axis
for the selected polytropic branch with critical flux. -/
theorem bondi_polytropic_positive_axis_unique (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiPolytropicCriticalFlow p γ ρ₁ v₁)
    (h₂ : IsBondiPolytropicCriticalFlow p γ ρ₂ v₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Ioi 0) ∧ Set.EqOn v₁ v₂ (Set.Ioi 0) := by
  sorry

end Coelestis.Astrophysics
