import CoelestisStatements.CriticalPhenomena.HarrisStripNormalization
import Mathlib.Tactic

/-!
# CP-127 · First entrance at a fixed reflected planar barrier

Fix a lattice walk crossing the lower square from bottom to top. It and its
reflection about the top of that square give a separator inside the taller
rectangle. A right-to-left open crossing first reaches the lower walk or
its reflection. The two first-entrance events have equal probability under
homogeneous Bernoulli bond percolation. Consequently each has probability
at least half that of a full horizontal crossing.

The barrier is deterministic and its edges need not be open. Choosing a
random leftmost open crossing and proving its coordinate independence
are separate steps of Bollobás and Riordan, arXiv:math/0410359, Lemma 6.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- Reflection of the grid about the horizontal line of integer height n. -/
def harrisHeightReflection (n : ℤ) : gridGraphZ2 ≃g gridGraphZ2 :=
  gridReflectYIso.trans (gridTranslateIso (0, 2 * n))

/-- First entrance to the barrier at a target vertex, along an open walk starting in the region.
A starting vertex already in the target is allowed. Otherwise the whole prefix before the last
edge must avoid the barrier. -/
noncomputable def harrisFirstMeetEvent (region start barrier target : Set (ℤ × ℤ)) : Set HarrisConfig :=
  if (region ∩ start ∩ target).Nonempty then univ else
    ⋃ u ∈ start ∩ (region \ barrier), ⋃ a ∈ region \ barrier, ⋃ b ∈ region ∩ target,
      (harrisOpenStripConfig (region \ barrier) ⁻¹' gridGraphZ2.bondConnEvent u a) ∩
        {ω | (gridGraphZ2.bondOpenGraph ω).Adj a b}

/-- The first-entrance event from the right boundary of the rectangle with the reflected barrier. -/
noncomputable def harrisFixedBarrierHit (m n : ℤ) (lower target : Set (ℤ × ℤ)) : Set HarrisConfig :=
  harrisFirstMeetEvent {u | 0 ≤ u.1 ∧ u.1 ≤ m ∧ 0 ≤ u.2 ∧ u.2 ≤ 2 * n} {u | u.1 = m}
    (lower ∪ harrisHeightReflection n '' lower) target

/-- The two first-entrance events at a deterministic barrier and its reflection have equal probability. -/
theorem harris_fixedBarrier_hits_equal (p : unitInterval) (m n : ℤ) (lower : Set (ℤ × ℤ)) :
    gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n lower lower) =
      gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n lower (harrisHeightReflection n '' lower)) := by
  sorry

/-- Every open horizontal crossing reaches either the lower fixed walk or its reflection first. -/
theorem harris_fixedBarrier_crossing_subset_hits (m n : ℤ) (hn : 0 ≤ n) (hnm : n ≤ m)
    {a b : ℤ × ℤ} (P : gridGraphZ2.Walk a b) (ha : a.2 = 0) (hb : b.2 = n)
    (hP : ∀ u ∈ P.support, 0 ≤ u.1 ∧ u.1 ≤ n ∧ 0 ≤ u.2 ∧ u.2 ≤ n) :
    let lower : Set (ℤ × ℤ) := {x | x ∈ P.support}
    harrisOpenRectangleCrossing m (2 * n) ⊆
      harrisFixedBarrierHit m n lower lower ∪
        harrisFixedBarrierHit m n lower (harrisHeightReflection n '' lower) := by
  sorry

/-- First entrance at the lower fixed barrier has probability at least half the horizontal
crossing probability, expressed by doubling the first-entrance probability. -/
theorem harris_fixedBarrier_hit_lower_bound (p : unitInterval) (m n : ℤ) (hn : 0 ≤ n) (hnm : n ≤ m)
    {a b : ℤ × ℤ} (P : gridGraphZ2.Walk a b) (ha : a.2 = 0) (hb : b.2 = n)
    (hP : ∀ u ∈ P.support, 0 ≤ u.1 ∧ u.1 ≤ n ∧ 0 ≤ u.2 ∧ u.2 ≤ n) :
    gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing m (2 * n)) ≤
      2 * gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n {x | x ∈ P.support} {x | x ∈ P.support}) := by
  sorry

end Coelestis.CriticalPhenomena
