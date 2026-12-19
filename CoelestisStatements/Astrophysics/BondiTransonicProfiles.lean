import CoelestisStatements.Astrophysics.BondiPolytropicSonicSlope

/-!
# AC-16 · Normalized transonic Bondi Mach profiles and sonic slopes

The selected branch of the normalized Bernoulli relation is supersonic inside
the sonic radius and subsonic outside it. For each positive normalized radius
it has one Mach value. Choosing these values constructs a profile, whose
derivative at the sonic point follows from the existing sonic-slope lemmas.
The polytropic result assumes 1 < γ < 5/3. These statements concern the
normalized Mach relation and the derivative at radius one.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- Isothermal transit through the sonic point, with sonic slope −1. -/
theorem bondi_isothermal_transonic_profile :
    ∃ M : ℝ → ℝ, (∀ x, 0 < x → IsBondiIsothermalMach x (M x)) ∧
      HasDerivAt M (-1) 1 := by
  sorry

/-- The selected polytropic Mach relation, with its normalized Bernoulli factors explicit. -/
def IsBondiPolytropicProfileAt (γ x m : ℝ) : Prop :=
  let twoPowers := fun (a b u : ℝ) => b / (a + b) * u ^ a + a / (a + b) * u ^ (-b)
  let b := bondiPolytropicExponent γ
  0 < m ∧ twoPowers (2 - b) b m = twoPowers (2 * b) (1 - 2 * b) x ∧
    (x < 1 → 1 < m) ∧ (1 < x → m < 1) ∧ (x = 1 → m = 1)

/-- Polytropic transit with sonic slope −√((5 − 3γ)/2) for 1 < γ < 5/3. -/
theorem bondi_polytropic_transonic_profile (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) :
    ∃ M : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (M x)) ∧
      HasDerivAt M (-Real.sqrt ((5 - 3 * γ) / 2)) 1 := by
  sorry

end Coelestis.Astrophysics
