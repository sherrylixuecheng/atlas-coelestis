import Coelestis.Surface.WulffGridRigidity

/-!
# SF-24 · Scope-closed finite-grid Wulff perimeter and rigidity

The hypotheses explicitly restrict the result to finite subsets of the
integer square grid with positive horizontal and vertical facet weights.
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
  constructor
  · exact wulff_grid_perimeter_bound S a b ha.le hb.le
  · intro hEq
    exact wulff_grid_perimeter_rigidity S a b ha hb hEq

end Coelestis.Surface
