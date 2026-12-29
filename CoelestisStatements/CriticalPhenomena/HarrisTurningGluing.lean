import CoelestisStatements.CriticalPhenomena.HarrisTurningEventBound
import Mathlib.Tactic

/-!
# CP-130 · Gluing two turning events across the lower square

The right turning event supplies a vertical crossing of the lower square
attached to the right side. Reflecting about (x=n/2) supplies the left
turning event. A horizontal open crossing of the lower square meets both
vertical walks. The four contact vertices can be joined inside the original
open graph. Translating the resulting walk gives a horizontal crossing
of the ordinary rectangle of length (2m-n) and height (2n).

This is the deterministic gluing in Bollobás and Riordan,
arXiv:math/0410359, Corollary 7 and Figure 4. It is independent of the
probabilistic turning-event bound.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set
open scoped Classical

namespace Coelestis.CriticalPhenomena

/-- Pull back bond states along a square-grid automorphism. -/
def harrisGluePull (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) : HarrisConfig :=
  fun a ↦ ω (e.toHom.mapEdgeSet a)

/-- The right turning event viewed across the vertical line of reflection. -/
def harrisLeftTurningEvent (m n : ℤ) : Set HarrisConfig :=
  harrisGluePull (gridReflectXIso.trans (gridTranslateIso (n, 0))) ⁻¹' harrisTurningEvent m n

/-- Crossing the union rectangle with its left edge at (n-m). -/
def harrisGluedCrossingEvent (m n : ℤ) : Set HarrisConfig :=
  harrisGluePull (gridTranslateIso (n - m, 0)) ⁻¹' harrisOpenRectangleCrossing (2 * m - n) (2 * n)

/-- Two reflected turns and a lower-square crossing glue to a crossing
of the full rectangle with left edge (n-m) and right edge (m). -/
theorem harris_turns_and_square_crossing_glue (m n : ℤ) (hn : 0 ≤ n) (hm : n ≤ m) :
    harrisTurningEvent m n ∩ harrisLeftTurningEvent m n ∩ harrisOpenRectangleCrossing n n ⊆
      harrisGluedCrossingEvent m n := by
  sorry

end Coelestis.CriticalPhenomena
