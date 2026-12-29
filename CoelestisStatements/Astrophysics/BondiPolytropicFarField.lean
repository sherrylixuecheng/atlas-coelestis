import CoelestisStatements.Astrophysics.BondiTransonicProfiles

/-!
# AC-16 · Far field of the selected polytropic Bondi branch

For 1 < γ < 5/3, the normalized Bernoulli relation determines x² times
the Mach number by a positive real power. The outer branch is subsonic,
which bounds the rescaled Mach number and shows that Mach tends to zero.
The same relation gives the exact inverse-square Mach coefficient and
the limiting squared sound-speed ratio relative to the sonic point.

This concerns the selected normalized steady spherical branch. It does
not construct differentiable physical fields at all radii or prove existence
for the time-dependent hydrodynamic equations.
Source: Bondi (1952), DOI 10.1093/mnras/112.2.195.
Catalogue id: AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter
open scoped Topology

/-- The polytropic Bernoulli relation gives an explicit power for the rescaled Mach number. -/
theorem bondi_polytropic_radiusSq_mach {γ x m : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (hx : 0 < x)
    (hm : IsBondiPolytropicProfileAt γ x m) :
    x ^ 2 * m =
      ((m ^ 2 / 2 + 1 / (γ - 1)) / (1 / (γ - 1) - 3 / 2 + 2 / x)) ^
        (1 / bondiPolytropicExponent γ) := by
  sorry

/-- On the selected outer branch the Mach number has an inverse-square leading term. -/
theorem bondi_polytropic_far_mach (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto m atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x ^ 2 * m x) atTop
        (𝓝 ((2 / (5 - 3 * γ)) ^ (1 / bondiPolytropicExponent γ))) := by
  sorry

/-- The squared sound speed divided by its sonic value matches the Bernoulli far-field ratio. -/
theorem bondi_polytropic_far_soundSq_ratio (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto (fun x : ℝ => (m x * x ^ 2) ^ (-bondiPolytropicExponent γ)) atTop
      (𝓝 ((5 - 3 * γ) / 2)) := by
  sorry

end Coelestis.Astrophysics
