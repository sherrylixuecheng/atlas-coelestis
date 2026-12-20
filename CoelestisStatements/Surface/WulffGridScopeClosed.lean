import CoelestisStatements.Surface.WulffGridRigidity

/-!
# SF-24 · Scope-closed finite-grid Wulff perimeter and rigidity

This statement fixes a finite set of integer square-grid cells and positive
horizontal and vertical facet weights.  It assembles the weighted perimeter
bound with its equality rigidity.  It does not cover Young contact angles,
continuous Wulff shapes, arbitrary finite normal sets, or an anisotropic
variational derivation.
-/

set_option autoImplicit false
namespace Coelestis.Surface

theorem wulff_grid_scope_closed (S : Finset (ℤ × ℤ)) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    16 * a * b * (S.card : ℝ) ≤ (wulffGridPerimeter S a b) ^ 2 ∧
      ((wulffGridPerimeter S a b) ^ 2 = 16 * a * b * (S.card : ℝ) →
        let X := S.image Prod.fst
        let Y := S.image Prod.snd
        S = X ×ˢ Y ∧ a * (X.card : ℝ) = b * (Y.card : ℝ) ∧
          (∀ u ∈ X, ∀ v ∈ X, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ X) ∧
          (∀ u ∈ Y, ∀ v ∈ Y, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ Y)) := by
  sorry

end Coelestis.Surface
