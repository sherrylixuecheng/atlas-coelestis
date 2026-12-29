import CoelestisStatements.Astrophysics.BondiTransonicProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# AC-46 · Inner free fall on the selected polytropic Bondi branch

Assume the normalized critical Bondi branch of a steady spherical Newtonian
flow, with 1 < γ < 5/3 and radius measured in sonic-radius units. The inner
root is supersonic. The separated Bernoulli equation gives the leading
Mach power law after multiplication by the appropriately scaled radius.
The enthalpy term is negligible relative to the point-mass potential, and
the speed in sonic-speed units has the free-fall coefficient two.
The endpoint γ = 5/3 and continuation at radius zero are separate problems.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The inner Mach number diverges with a fixed exponent and coefficient. -/
theorem bondi_polytropic_inner_mach (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto m (𝓝[>] 0) atTop ∧
      Tendsto (fun x : ℝ => x ^ ((5 - 3 * γ) / 4) * m x) (𝓝[>] 0)
        (𝓝 ((4 : ℝ) ^ ((γ + 1) / 4))) := by
  sorry

/-- The squared sound-speed ratio is negligible on the inverse-radius scale,
and the normalized inward velocity approaches free fall on the square-root scale. -/
theorem bondi_polytropic_inner_sound_and_speed (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto (fun x : ℝ => x * (m x * x ^ 2) ^ (-bondiPolytropicExponent γ))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      Real.sqrt x * m x * Real.sqrt ((m x * x ^ 2) ^ (-bondiPolytropicExponent γ)))
      (𝓝[>] 0) (𝓝 2) := by
  sorry

end Coelestis.Astrophysics
