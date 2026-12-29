import CoelestisStatements.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Positive-radius regularity of the selected transonic profiles

The Mach number is selected by the critical Bernoulli relation on the
supersonic branch inside the sonic radius and the subsonic branch outside it.
Away from the sonic point the derivative of the Mach potential is nonzero,
so local inversion makes the selected profile differentiable. At the sonic
point the existing branch theorem supplies the derivative. The polytropic
part requires 1 < γ < 5/3. The result concerns the steady radial profile.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Set

/-- The selected isothermal Mach profile is differentiable at every positive radius. -/
theorem bondi_isothermal_mach_differentiable (m : ℝ → ℝ)
    (hm : ∀ x, 0 < x → IsBondiIsothermalMach x (m x))
    (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ m x := by
  sorry

/-- The selected polytropic Mach profile is differentiable at every positive radius. -/
theorem bondi_polytropic_mach_differentiable (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (m : ℝ → ℝ) (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x))
    (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ m x := by
  sorry

end Coelestis.Astrophysics
