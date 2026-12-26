import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.LinearCombination

/-!
# EA-19 · Torque as twice the integral of the Prandtl function on a rectangular section

Theory: Saint-Venant torsion with Prandtl stresses `τ₁₃ = ∂₂Φ`, `τ₂₃ = -∂₁Φ`. The torque density is
`x τ₂₃ - y τ₁₃ = -(x ∂₁Φ + y ∂₂Φ)`.

Result: on `[a, b] × [c, d]`, for `Φ` with continuous partial derivatives and `Φ = 0` on the four
sides, the torque equals `2 ∬ Φ`. No sign, harmonicity or symmetry assumption on `Φ` is used.
The rectangle is a first simply connected section beyond the ellipse. For a section with a hole the
formula acquires the extra term `2 Φ_inner A_hole` (see the handoff note).

Proof idea: integrate by parts in each variable along the lines parallel to it and exchange the
order of integration in one of the two terms.
Catalogue id: EA-19. Draft author: Claude Opus 5.6. Unbuilt.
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

end Coelestis.Elasticity
