import CoelestisStatements.Surface.WulffGridPerimeter

/-!
# SF-09 · Equality in the weighted lattice perimeter bound

A finite set of lattice cells attaining the sharp two-dimensional perimeter
bound fills its two coordinate projections, and its aspect ratio balances
the two edge weights. Equality also forces each projection to be an integer
interval: an interior gap would create a second exposed edge in every line
through the gap. This is rigidity for finite square-grid cell sets.
-/

set_option autoImplicit false
namespace Coelestis.Surface

open Finset

/-- Every equality case for positive edge weights is a filled rectangle with balanced weights. -/
theorem wulff_grid_perimeter_rigidity (S : Finset (ℤ × ℤ)) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hEq : (wulffGridPerimeter S a b) ^ 2 = 16 * a * b * (S.card : ℝ)) :
    let X := S.image Prod.fst
    let Y := S.image Prod.snd
    S = X ×ˢ Y ∧ a * (X.card : ℝ) = b * (Y.card : ℝ) ∧
      (∀ u ∈ X, ∀ v ∈ X, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ X) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ∀ w : ℤ, u ≤ w → w ≤ v → w ∈ Y) := by
  sorry

end Coelestis.Surface
