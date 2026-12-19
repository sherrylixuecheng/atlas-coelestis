import CoelestisStatements.CriticalPhenomena.PlanarXYLimit

/-!
# CP-22 · Positive semidefinite finite-volume XY correlations

The spin product at fixed angles is a Gram kernel of two-component
unit vectors. Integrating its quadratic form under the positive
Gibbs weight proves positivity for every finite set of sites.
This supplies the ordinary correlation positivity of the kernel.
The stronger duplicate-spin inequality and monotonicity under
adding bonds require separate arguments.
-/

set_option autoImplicit false
open MeasureTheory Matrix
open scoped BigOperators Matrix

namespace Coelestis.CriticalPhenomena

theorem planarXY_correlation_gram {ι : Type*} [Fintype ι]
    (n : ℕ) (β : ℝ) (site : ι → ℤ × ℤ) :
    (Matrix.of fun i j => planarXYCorrelation n β (site i) (site j)).PosSemidef := by
  sorry

end Coelestis.CriticalPhenomena
