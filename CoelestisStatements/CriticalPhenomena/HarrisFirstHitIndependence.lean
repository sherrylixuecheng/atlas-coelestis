import CoelestisStatements.CriticalPhenomena.HarrisFixedBarrierHit
import Mathlib.Tactic

/-!
# CP-128 · Coordinate independence for first entrance to a fixed barrier

In the deterministic graph with the barrier deleted, only vertices
reachable from the start can occur before the first entrance. Therefore the
event is jointly measurable in bonds internal to that accessible set and
bonds connecting it to the target. For a fixed reflected barrier, any
event measurable in the complementary coordinates is independent of the
first-entrance event. Their intersection obeys the corresponding product
lower bound from the fixed-barrier reflection argument.

The theorem does not assert that a random leftmost crossing gives an event
measurable in these complementary coordinates. That is a separate
geometric exploration step in Bollobás and Riordan, arXiv:math/0410359,
Lemma 6.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- Vertices reachable from the start using any grid bonds after deleting the barrier
and discarding vertices outside the region. -/
def harrisPreHitAccessible (region start barrier : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {a | a ∈ region \ barrier ∧ ∃ u ∈ start ∩ (region \ barrier),
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (region \ barrier) (fun _ ↦ true))).Reachable u a}

/-- The internal pre-entrance bonds and the possible final entrance bonds. -/
def harrisFirstHitBondBlock (region start barrier target : Set (ℤ × ℤ)) :
    Set gridGraphZ2.edgeSet :=
  {e | (∀ x ∈ e.val, x ∈ harrisPreHitAccessible region start barrier) ∨
    (∃ x ∈ e.val, x ∈ harrisPreHitAccessible region start barrier) ∧
      ∃ y ∈ e.val, y ∈ region ∩ target}

/-- The first-entrance bond block for the lower half of a reflected barrier. -/
def harrisFixedBarrierBondBlock (m n : ℤ) (lower : Set (ℤ × ℤ)) : Set gridGraphZ2.edgeSet :=
  harrisFirstHitBondBlock {u | 0 ≤ u.1 ∧ u.1 ≤ m ∧ 0 ≤ u.2 ∧ u.2 ≤ 2 * n} {u | u.1 = m}
    (lower ∪ harrisHeightReflection n '' lower) lower

/-- First entrance is measurable in bonds internal to the deterministically accessible prefix
region and the bonds joining that region to the target. -/
theorem harris_firstMeetEvent_measurable_bondBlock (region start barrier target : Set (ℤ × ℤ)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : HarrisConfig) ↦ ω e)
      (harrisFirstHitBondBlock region start barrier target)]
      (harrisFirstMeetEvent region start barrier target) := by
  sorry

/-- The fixed lower barrier's first-entrance probability retains its lower bound after
intersecting with any event measured in the complementary coordinates. The statement uses
products of masses, so it applies even to an event of probability zero. -/
theorem harris_fixedBarrier_inter_lower_of_complementary (p : unitInterval) (m n : ℤ)
    (hn : 0 ≤ n) (hnm : n ≤ m) {a b : ℤ × ℤ} (P : gridGraphZ2.Walk a b)
    (ha : a.2 = 0) (hb : b.2 = n)
    (hP : ∀ u ∈ P.support, 0 ≤ u.1 ∧ u.1 ≤ n ∧ 0 ≤ u.2 ∧ u.2 ≤ n)
    (E : Set HarrisConfig)
    (hE : MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : HarrisConfig) ↦ ω e)
      (harrisFixedBarrierBondBlock m n {x | x ∈ P.support})ᶜ] E) :
    gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing m (2 * n)) * gridGraphZ2.bondMeasure p E ≤
      2 * gridGraphZ2.bondMeasure p
        (harrisFixedBarrierHit m n {x | x ∈ P.support} {x | x ∈ P.support} ∩ E) := by
  sorry

end Coelestis.CriticalPhenomena
