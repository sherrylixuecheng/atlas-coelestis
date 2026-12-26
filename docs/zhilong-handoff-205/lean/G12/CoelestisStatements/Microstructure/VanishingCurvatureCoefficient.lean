import CoelestisStatements.Microstructure.CurvatureCoarseningBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MK-11 · Parabolic growth needs a coefficient that does not vanish

Theory: reduced curvature law `L' = a(t)/L` with `L > 0`.

Result: for `a(t) = 1/(1+t) > 0` the solution is `L(t) = √(1 + 2 log(1+t))`. It is unbounded in
the model, and `L(t)/√t → 0`, so positivity of `a` at every time does not give square-root growth.
The condition `a(t) → A > 0` (or the uniform lower bound in the two-sided estimate) is needed.

Proof idea: differentiate the explicit solution and apply `curvature_coarsening_limit` with
`A = 0`.
Catalogue id: MK-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Microstructure

/-- Explicit solution of `L' = 1/((1+t) L)` with `L(0) = 1`. -/
noncomputable def slowCoarseningLength (t : ℝ) : ℝ := Real.sqrt (1 + 2 * Real.log (1 + t))

/-- The explicit length is positive at nonnegative times. -/
theorem slowCoarseningLength_pos {t : ℝ} (ht : 0 ≤ t) : 0 < slowCoarseningLength t := by
  sorry

/-- It solves the reduced curvature law with the positive coefficient `1/(1+t)`. -/
theorem slowCoarseningLength_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt slowCoarseningLength ((1 / (1 + t)) / slowCoarseningLength t) t := by
  sorry

/-- **No square-root growth** although the coefficient is positive at every time. -/
theorem slowCoarseningLength_div_sqrt_tendsto_zero :
    Tendsto (fun t => slowCoarseningLength t / Real.sqrt t) atTop (𝓝 0) := by
  sorry

/-- Consequently no positive constant gives an eventual parabolic lower bound. -/
theorem slowCoarseningLength_no_parabolic_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c * Real.sqrt t ≤ slowCoarseningLength t := by
  sorry

end Coelestis.Microstructure
