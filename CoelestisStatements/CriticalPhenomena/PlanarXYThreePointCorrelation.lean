import Mathlib.Algebra.QuadraticDiscriminant
import CoelestisStatements.CriticalPhenomena.PlanarXYCorrelationGram
import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Three-site constraints on free-box XY correlations

The two spins at x and y can be centered against the spin at z in the
three-site correlation Gram matrix. Positivity of the resulting quadratic
bounds the squared centered cross term by the product of its two diagonal
terms. A second choice of coefficients bounds the square of the sum of the
two correlations with z. The free-box limit preserves both inequalities.

The result concerns two-point correlations on three sites of the specified
planar rotor model. The inequalities give a local consistency constraint
and do not establish a temperature threshold or a decay law.
Catalogue id: CP-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Finite-volume constraints from the Gram matrix of the spins at three sites. -/
theorem planarXY_box_three_point_correlation (n : ℕ) (β : ℝ) (x y z : ℤ × ℤ) :
    let a := planarXYCorrelation n β x y
    let p := planarXYCorrelation n β x z
    let q := planarXYCorrelation n β y z
    (a - p * q) ^ 2 ≤ (1 - p ^ 2) * (1 - q ^ 2) ∧ (p + q) ^ 2 ≤ 2 * (1 + a) := by
  sorry

/-- The same three-site constraints hold for the canonical infinite-volume correlations. -/
theorem planarXY_free_three_point_correlation {β : ℝ} (hβ : 0 ≤ β) (x y z : ℤ × ℤ) :
    let a := FreeXY.freeCorrelation β x y
    let p := FreeXY.freeCorrelation β x z
    let q := FreeXY.freeCorrelation β y z
    (a - p * q) ^ 2 ≤ (1 - p ^ 2) * (1 - q ^ 2) ∧ (p + q) ^ 2 ≤ 2 * (1 + a) := by
  sorry

/-- Two correlations of at least r with a common site force a lower bound of 2r²−1. -/
theorem planarXY_free_correlation_lower_of_common_site {β r : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (x y z : ℤ × ℤ)
    (hp : r ≤ FreeXY.freeCorrelation β x z) (hq : r ≤ FreeXY.freeCorrelation β y z) :
    2 * r ^ 2 - 1 ≤ FreeXY.freeCorrelation β x y := by
  sorry

end Coelestis.CriticalPhenomena
