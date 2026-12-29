import CoelestisStatements.CriticalPhenomena.HarrisFixedAspectReduction
import PaperLib.Probability.Percolation.PlanarCrossing

/-!
# CP-126 · The self-dual square bound for ordinary rectangular events

The existing self-dual crossing theorem uses a rectangle of lattice height
(n-1) with some boundary bonds omitted. Every such crossing is a crossing
of the ordinary closed (n)-by-(n) square. Therefore any ordinary
integer rectangle with positive horizontal length (n) and vertical
width at least (n) has horizontal crossing probability at least one half
at density one half.

The result supplies the square starting estimate, and excludes no
boundary bonds from the ordinary rectangle. The positive uniform bound
for crossings in the long direction of rectangles is separate. See
Bollobás and Riordan, arXiv:math/0410359, Corollary 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- The bond-restricted self-dual rectangle crossing is an ordinary closed-square crossing. -/
theorem harris_selfDualRectangleCrossing_subset_square (n : ℕ) :
    rectLRCrossing n ⊆ harrisOpenRectangleCrossing n n := by
  sorry

/-- At density one half, an ordinary rectangle crossed along its shorter dimension
has crossing probability at least one half. -/
theorem harris_half_le_openRectangleCrossing_of_length_le_width {n : ℕ} {W : ℤ}
    (hn : 0 < n) (hWide : (n : ℤ) ≤ W) :
    ENNReal.ofReal (1 / 2) ≤ gridGraphZ2.bondMeasure harrisHalf (harrisOpenRectangleCrossing n W) := by
  sorry

end Coelestis.CriticalPhenomena
