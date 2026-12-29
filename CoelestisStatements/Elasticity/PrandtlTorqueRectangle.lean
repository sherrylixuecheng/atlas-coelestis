import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.LinearCombination

/-!
# EA-19 · Torque as twice the integral of the Prandtl function on a rectangular section

Theory: Saint-Venant torsion with Prandtl stresses `τ₁₃ = ∂₂Φ`, `τ₂₃ = -∂₁Φ`. The torque density is
`x τ₂₃ - y τ₁₃ = -(x ∂₁Φ + y ∂₂Φ)`.

For a globally continuously differentiable `Φ` with zero trace on all four sides, the integral of
this torque density equals `2 ∬ Φ`. The interval integrals are oriented, so the identity also
allows either pair of endpoints to be reversed. The Prandtl boundary value problem and torque
identities on other cross-sections are outside this result.

The set-integral formulation uses the closed rectangle with product Lebesgue measure and the
vendored torque evaluated at the section `x₃ = 0`. Each reversed interval contributes one minus
sign when converting to oriented iterated integration.

Proof idea: integrate by parts in each variable along the lines parallel to it and exchange the
order of integration in one of the two terms.
Catalogue id: EA-19. Draft author: Claude Opus 5.6.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- One-dimensional identity `∫ s f' = -∫ f` when `f` vanishes at both ends. -/
theorem integral_id_mul_deriv_of_vanishing {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (ha : f a = 0) (hb : f b = 0) :
    (∫ s in a..b, s * f' s) = -∫ s in a..b, f s := by
  sorry

/-- **`T = 2∬Φ` on a rectangle.** `Φ₁`, `Φ₂` are the partial derivatives of `Φ`. -/
theorem prandtl_torque_rectangle {Φ Φ₁ Φ₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (hΦ₁ : Continuous (Function.uncurry Φ₁))
    (hΦ₂ : Continuous (Function.uncurry Φ₂))
    (hD₁ : ∀ x y, HasDerivAt (fun s => Φ s y) (Φ₁ x y) x)
    (hD₂ : ∀ x y, HasDerivAt (fun s => Φ x s) (Φ₂ x y) y)
    (hLeft : ∀ y ∈ uIcc c d, Φ a y = 0) (hRight : ∀ y ∈ uIcc c d, Φ b y = 0)
    (hBottom : ∀ x ∈ uIcc a b, Φ x c = 0) (hTop : ∀ x ∈ uIcc a b, Φ x d = 0) :
    (∫ x in a..b, ∫ y in c..d, (x * -Φ₁ x y - y * Φ₂ x y)) =
      2 * ∫ x in a..b, ∫ y in c..d, Φ x y := by
  sorry

open ContinuumMechanics.Torsion

/-- The oriented iterated integral of the shear torque density is the vendored set-integral
torque, with one sign for each direction of integration. The integrability hypothesis uses
the product Lebesgue measure on the closed section. -/
theorem rectangle_iterated_integral_eq_signed_torque
    {τ₁₃ τ₂₃ : (Fin 3 → ℝ) → ℝ} {a b c d : ℝ}
    (hDensity : IntegrableOn (fun p => p.1 * τ₂₃ (pt p) - p.2 * τ₁₃ (pt p))
      (uIcc a b ×ˢ uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, (x * τ₂₃ (pt (x, y)) - y * τ₁₃ (pt (x, y)))) =
      (if a ≤ b then 1 else -1) * (if c ≤ d then 1 else -1) *
        torque τ₁₃ τ₂₃ (uIcc a b ×ˢ uIcc c d) := by
  sorry

/-- For a globally C¹ Prandtl function with zero trace on the four sides, the vendored torque
of its Prandtl stresses equals twice its area integral over the closed rectangular section. -/
theorem prandtl_torque_rectangle_setIntegral {Φ Φ₁ Φ₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (hΦ₁ : Continuous (Function.uncurry Φ₁))
    (hΦ₂ : Continuous (Function.uncurry Φ₂))
    (hD₁ : ∀ x y, HasDerivAt (fun s => Φ s y) (Φ₁ x y) x)
    (hD₂ : ∀ x y, HasDerivAt (fun s => Φ x s) (Φ₂ x y) y)
    (hLeft : ∀ y ∈ uIcc c d, Φ a y = 0) (hRight : ∀ y ∈ uIcc c d, Φ b y = 0)
    (hBottom : ∀ x ∈ uIcc a b, Φ x c = 0) (hTop : ∀ x ∈ uIcc a b, Φ x d = 0) :
    torque (fun z => Φ₂ (z 0) (z 1)) (fun z => -Φ₁ (z 0) (z 1)) (uIcc a b ×ˢ uIcc c d) =
      2 * ∫ p in uIcc a b ×ˢ uIcc c d, Function.uncurry Φ p := by
  sorry

end Coelestis.Elasticity
