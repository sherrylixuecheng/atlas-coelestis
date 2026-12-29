import CoelestisStatements.CriticalPhenomena.HarrisFirstHitIndependence
import Mathlib.Tactic

/-!
# CP-129 · The turning-event probability from measurable crossing certificates

The turning event consists of an open vertical crossing of the lower square
attached by an open walk to the right side of the larger rectangle. A
first entrance at a fixed lower crossing proves this attachment whenever
the lower crossing itself is open.

For a finite measurable partition selecting open lower crossings, assume
each selection cell uses only bonds complementary to the corresponding
first-entrance block. The fixed-crossing product bound can then be summed
over the disjoint selection cells, giving the turning-event inequality
of Bollobás and Riordan, arXiv:math/0410359, Lemma 6. Existence of a
partition with those certificates remains an input.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- Record that the grid walk is open and crosses the lower square vertically. -/
def harrisOpenSquareVerticalWalk (n : ℤ) (ω : HarrisConfig) {u v : ℤ × ℤ}
    (P : gridGraphZ2.Walk u v) : Prop :=
  u.2 = 0 ∧ v.2 = n ∧ (∀ x ∈ P.support, 0 ≤ x.1 ∧ x.1 ≤ n ∧ 0 ≤ x.2 ∧ x.2 ≤ n) ∧
    ∀ e ∈ P.edges, e ∈ (gridGraphZ2.bondOpenGraph ω).edgeSet

/-- The ordinary vertical open crossing event of the lower square. -/
def harrisOpenSquareVertical (n : ℤ) : Set HarrisConfig :=
  {ω | ∃ (u v : ℤ × ℤ) (P : gridGraphZ2.Walk u v), harrisOpenSquareVerticalWalk n ω P}

/-- The lower-square open vertical crossing is attached to the right boundary
by an open walk inside the larger rectangle. -/
def harrisTurningEvent (m n : ℤ) : Set HarrisConfig :=
  {ω | ∃ (u v : ℤ × ℤ) (P : gridGraphZ2.Walk u v), harrisOpenSquareVerticalWalk n ω P ∧
    ∃ c ∈ P.support, ∃ z : ℤ × ℤ, z.1 = m ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 * n ∧
      (gridGraphZ2.bondOpenGraph
        (harrisOpenStripConfig {x | 0 ≤ x.1 ∧ x.1 ≤ m ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 * n} ω)).Reachable z c}

/-- First entrance to an already open lower crossing proves the turning event. -/
theorem harris_turningEvent_of_open_crossing_hit (m n : ℤ) {ω : HarrisConfig}
    {u v : ℤ × ℤ} (P : gridGraphZ2.Walk u v)
    (hOpen : harrisOpenSquareVerticalWalk n ω P)
    (hHit : ω ∈ harrisFixedBarrierHit m n {x | x ∈ P.support} {x | x ∈ P.support}) :
    ω ∈ harrisTurningEvent m n := by
  sorry

/-- A finite family of disjoint crossing-selection cells with complementary
coordinate certificates gives the turning-event probability estimate. -/
theorem harris_turningEvent_lower_of_finite_selector
    {ι : Type*} [Fintype ι] (p : unitInterval) (m n : ℤ) (hn : 0 ≤ n) (hnm : n ≤ m)
    (u v : ι → ℤ × ℤ) (P : ∀ i, gridGraphZ2.Walk (u i) (v i))
    (hu : ∀ i, (u i).2 = 0) (hv : ∀ i, (v i).2 = n)
    (hSquare : ∀ i, ∀ x ∈ (P i).support, 0 ≤ x.1 ∧ x.1 ≤ n ∧ 0 ≤ x.2 ∧ x.2 ≤ n)
    (E : ι → Set HarrisConfig) (hDisjoint : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (hCover : harrisOpenSquareVertical n ⊆ ⋃ i, E i)
    (hOpen : ∀ i ω, ω ∈ E i → harrisOpenSquareVerticalWalk n ω (P i))
    (hCert : ∀ i, MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : HarrisConfig) ↦ ω e)
      (harrisFixedBarrierBondBlock m n {x | x ∈ (P i).support})ᶜ] (E i)) :
    gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing m (2 * n)) *
      gridGraphZ2.bondMeasure p (harrisOpenSquareVertical n) ≤
        2 * gridGraphZ2.bondMeasure p (harrisTurningEvent m n) := by
  sorry

end Coelestis.CriticalPhenomena
