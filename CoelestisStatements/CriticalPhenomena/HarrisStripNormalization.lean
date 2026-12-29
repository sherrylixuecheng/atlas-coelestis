import CoelestisStatements.CriticalPhenomena.HarrisDyadicStripEvents
import Mathlib.Tactic

/-!
# CP-124 · A single rectangular crossing family for the annular threshold criterion

All four dual-open strip crossings in the square annulus of radii (r,R)
have the same probability as the ordinary left-to-right crossing of
([0,2R]\times[0,R-r]) at the complementary bond density. The changes of
coordinates are translations or a coordinate swap followed by a translation.
At density one half, one lower bound for this family of rectangles supplies
all four hypotheses of the dyadic enclosure criterion.

The uniform rectangular crossing bound remains an input. See Bollobás and
Riordan, arXiv:math/0410359, Corollary 7, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- Keep only original open bonds whose endpoints both belong to the prescribed region. -/
noncomputable def harrisOpenStripConfig (region : Set (ℤ × ℤ)) (ω : HarrisConfig) : HarrisConfig :=
  harrisStripConfig region (planarDualConfigEquiv.symm ω)

/-- The unshifted lattice rectangle's left-to-right open crossing event. -/
def harrisOpenRectangleCrossing (L W : ℤ) : Set HarrisConfig :=
  {ω | ∃ u ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} : Set (ℤ × ℤ)),
    u.1 = 0 ∧ ∃ v ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} : Set (ℤ × ℤ)),
      v.1 = L ∧
        (gridGraphZ2.bondOpenGraph
          (harrisOpenStripConfig {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} ω)).Reachable u v}

/-- All four annular dual crossings reduce to one ordinary left-to-right rectangle crossing
at the complementary Bernoulli density. -/
theorem harris_annulusStrip_measure_eq_rectangle (p : unitInterval) (R r : ℤ) (j : Fin 4) :
    gridGraphZ2.bondMeasure p (harrisAnnulusStripEvent R r j) =
      gridGraphZ2.bondMeasure (unitInterval.symm p) (harrisOpenRectangleCrossing (2 * R) (R - r)) := by
  sorry

/-- At density one half a positive uniform lower bound for the one ordinary rectangle family
used by the dyadic annuli suffices for the square-lattice critical threshold. -/
theorem harris_half_threshold_of_ordinary_rectangle_bounds {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ n : ℕ, let R : ℤ := (((2 : ℕ) ^ (n + 1) : ℕ) : ℤ) - 1
      let r : ℤ := ((2 : ℕ) ^ n : ℕ)
      ε ≤ gridGraphZ2.bondMeasure harrisHalf (harrisOpenRectangleCrossing (2 * R) (R - r)))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
