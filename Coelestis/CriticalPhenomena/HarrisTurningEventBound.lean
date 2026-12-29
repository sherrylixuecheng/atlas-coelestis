import Coelestis.CriticalPhenomena.HarrisFirstHitIndependence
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

private theorem harris_mask_open_mono (ω : HarrisConfig) {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) :
    gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω) ≤
      gridGraphZ2.bondOpenGraph (harrisOpenStripConfig T ω) := by
  apply gridGraphZ2.bondOpenGraph_mono
  intro e
  by_cases h : ∀ x ∈ e.val, x ∈ S
  · have h' : ∀ x ∈ e.val, x ∈ T := fun x hx ↦ hST (h x hx)
    simp only [harrisOpenStripConfig, harrisStripConfig, ite_eq_left h, ite_eq_left h',
      MeasurableEquiv.apply_symm_apply, le_rfl]
  · simp only [harrisOpenStripConfig, harrisStripConfig, ite_eq_right h, Bool.false_le]

private theorem harris_mask_adj_of_open {ω : HarrisConfig} {R : Set (ℤ × ℤ)}
    {a b : ℤ × ℤ} (hOpen : (gridGraphZ2.bondOpenGraph ω).Adj a b) (ha : a ∈ R) (hb : b ∈ R) :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig R ω)).Adj a b := by
  obtain ⟨h, he⟩ := (gridGraphZ2.bondOpenGraph_adj _ _ _).mp hOpen
  exact (gridGraphZ2.bondOpenGraph_adj _ _ _).mpr ⟨h, by
    simpa only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq, ite_eq_left (And.intro ha hb)] using he⟩

/-- First entrance to an already open lower crossing proves the turning event. -/
theorem harris_turningEvent_of_open_crossing_hit (m n : ℤ) {ω : HarrisConfig}
    {u v : ℤ × ℤ} (P : gridGraphZ2.Walk u v)
    (hOpen : harrisOpenSquareVerticalWalk n ω P)
    (hHit : ω ∈ harrisFixedBarrierHit m n {x | x ∈ P.support} {x | x ∈ P.support}) :
    ω ∈ harrisTurningEvent m n := by
  let R : Set (ℤ × ℤ) := {x | 0 ≤ x.1 ∧ x.1 ≤ m ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 * n}
  let start : Set (ℤ × ℤ) := {z | z.1 = m}
  let PSet : Set (ℤ × ℤ) := {x | x ∈ P.support}
  let B := PSet ∪ harrisHeightReflection n '' PSet
  change ω ∈ harrisFirstMeetEvent R start B PSet at hHit
  by_cases hInitial : (R ∩ start ∩ PSet).Nonempty
  · obtain ⟨z, ⟨hz, hzRight⟩, hzP⟩ := hInitial
    exact ⟨u, v, P, hOpen, z, hzP, z, hzRight, hz.2.2.1, hz.2.2.2, ⟨Walk.nil⟩⟩
  · rw [harrisFirstMeetEvent, ite_eq_right hInitial] at hHit
    obtain ⟨z, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨hz, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨a, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨ha, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨b, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨hb, hHit⟩ := mem_iUnion.mp hHit
    obtain ⟨W⟩ := (gridGraphZ2.mem_bondConnEvent _ _ _).mp hHit.1
    let W' := W.mapLe (harris_mask_open_mono ω (show R \ B ⊆ R from sdiff_subset))
    have he := harris_mask_adj_of_open hHit.2 ha.1 hb.1
    exact ⟨u, v, P, hOpen, b, hb.2, z, hz.1, hz.2.1.2.2.1, hz.2.1.2.2.2, ⟨W'.concat he⟩⟩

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
  classical
  let μ := gridGraphZ2.bondMeasure p
  let H := μ (harrisOpenRectangleCrossing m (2 * n))
  let lower (i : ι) : Set (ℤ × ℤ) := {x | x ∈ (P i).support}
  let F (i : ι) := harrisFixedBarrierHit m n (lower i) (lower i)
  let J (i : ι) := F i ∩ E i
  let Z : gridGraphZ2.edgeSet → HarrisConfig → Bool := fun e ω ↦ ω e
  have hF (i : ι) : MeasurableSet (F i) := by
    have hBlock : MeasurableSet[TauCeti.Probability.blockSigma Z
        (harrisFixedBarrierBondBlock m n (lower i))] (F i) :=
      harris_firstMeetEvent_measurable_bondBlock _ _ _ _
    exact (TauCeti.Probability.blockSigma_le _ (fun e _ ↦ measurable_pi_apply e)) _ hBlock
  have hE (i : ι) : MeasurableSet (E i) :=
    (TauCeti.Probability.blockSigma_le _ (fun e _ ↦ measurable_pi_apply e)) _ (hCert i)
  have hJ (i : ι) : MeasurableSet (J i) := (hF i).inter (hE i)
  have hJDisj : Pairwise (fun i j ↦ Disjoint (J i) (J j)) :=
    fun i j hij ↦ (hDisjoint hij).mono inter_subset_right inter_subset_right
  have hTurning : (⋃ i, J i) ⊆ harrisTurningEvent m n := by
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    exact harris_turningEvent_of_open_crossing_hit m n (P i) (hOpen i ω hi.2) hi.1
  have hMass (i : ι) : H * μ (E i) ≤ 2 * μ (J i) :=
    harris_fixedBarrier_inter_lower_of_complementary p m n hn hnm (P i)
      (hu i) (hv i) (hSquare i) (E i) (hCert i)
  change H * μ (harrisOpenSquareVertical n) ≤ 2 * μ (harrisTurningEvent m n)
  calc
    H * μ (harrisOpenSquareVertical n) ≤ H * μ (⋃ i, E i) :=
      mul_le_mul' le_rfl (measure_mono hCover)
    _ = ∑ i, H * μ (E i) := by rw [measure_iUnion hDisjoint hE, tsum_fintype, Finset.mul_sum]
    _ ≤ ∑ i, 2 * μ (J i) := Finset.sum_le_sum fun i _ ↦ hMass i
    _ = 2 * μ (⋃ i, J i) := by rw [measure_iUnion hJDisj hJ, tsum_fintype, Finset.mul_sum]
    _ ≤ 2 * μ (harrisTurningEvent m n) := mul_le_mul' le_rfl (measure_mono hTurning)

end Coelestis.CriticalPhenomena
