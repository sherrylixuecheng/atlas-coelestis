import CoelestisStatements.CriticalPhenomena.HarrisStripNormalization
import Mathlib.Tactic

/-!
# CP-125 · A fixed-aspect crossing criterion for the annular threshold proof

A left-to-right open crossing can be truncated to any shorter nonnegative
integer length, and its width allowance can be enlarged. A straight run of
(L) independent open bonds gives a probability lower bound (p^L) for the
length-(L), width-zero rectangle. With these facts, the rectangles in the
dyadic annuli are covered by a bound for ordinary (14m)-by-(2m) rectangles,
including the two small scales via straight runs.

The uniform bound for that fixed aspect ratio remains an explicit input.
See Bollobás and Riordan, arXiv:math/0410359, Corollary 7 and Theorem 8.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- An open crossing of a longer and narrower integer rectangle supplies a crossing
after shortening it and allowing a wider strip. -/
theorem harris_openRectangleCrossing_subset {L W l w : ℤ}
    (hl : 0 ≤ l) (hLength : l ≤ L) (hWidth : W ≤ w) :
    harrisOpenRectangleCrossing L W ⊆ harrisOpenRectangleCrossing l w := by
  sorry

/-- The probability of a horizontal open run of (L) bonds lower bounds the
crossing probability of the length-(L) rectangle even at width zero. -/
theorem harris_openRectangle_width_zero_lower (p : unitInterval) (L : ℕ) :
    (unitInterval.toNNReal p : ℝ≥0∞) ^ L ≤
      gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing L 0) := by
  sorry

/-- A uniform positive crossing bound for the (14m)-by-(2m) rectangles
at all positive integer scales implies square-lattice criticality at one half. -/
theorem harris_half_threshold_of_fixed_aspect_bounds {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ m : ℕ, 0 < m → ε ≤ gridGraphZ2.bondMeasure harrisHalf
      (harrisOpenRectangleCrossing (14 * (m : ℤ)) (2 * (m : ℤ))))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
