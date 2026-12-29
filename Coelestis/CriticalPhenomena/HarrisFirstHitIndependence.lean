import Coelestis.CriticalPhenomena.HarrisFixedBarrierHit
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

private theorem masked_edge {S : Set (ℤ × ℤ)} {ω : HarrisConfig} {a b : ℤ × ℤ} :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj a b ∧ a ∈ S ∧ b ∈ S := by
  simp only [bondOpenGraph_adj, harrisOpenStripConfig, harrisStripConfig,
    MeasurableEquiv.apply_symm_apply, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h, hω⟩
    split at hω
    · exact ⟨⟨h, hω⟩, ‹a ∈ S ∧ b ∈ S›⟩
    · contradiction
  · rintro ⟨⟨h, hω⟩, ha, hb⟩
    exact ⟨h, by simpa only [ite_eq_left (And.intro ha hb)] using hω⟩

private theorem masked_support {S : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω)).Walk u v)
    (hu : u ∈ S) : ∀ x ∈ P.support, x ∈ S := by
  induction P with
  | nil => simpa
  | cons h _ ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun heq ↦ heq ▸ hu) (ih (masked_edge.mp h).2.2 x)

private theorem masked_reachable_accessible
    {region start barrier : Set (ℤ × ℤ)} {ω : HarrisConfig} {u a : ℤ × ℤ}
    (hu : u ∈ start ∩ (region \ barrier)) :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (region \ barrier) ω)).Reachable u a ↔
      a ∈ harrisPreHitAccessible region start barrier ∧
        (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig
          (harrisPreHitAccessible region start barrier) ω)).Reachable u a := by
  let S := region \ barrier
  let A := harrisPreHitAccessible region start barrier
  let H := gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S ω)
  let H₀ := gridGraphZ2.bondOpenGraph (harrisOpenStripConfig S (fun _ ↦ true))
  let H₁ := gridGraphZ2.bondOpenGraph (harrisOpenStripConfig A ω)
  have hLe : H ≤ H₀ := by
    intro a b hab
    obtain ⟨hOpen, ha, hb⟩ := masked_edge.mp hab
    exact masked_edge.mpr ⟨(gridGraphZ2.bondOpenGraph_adj _ _ _).mpr
      ⟨gridGraphZ2.bondOpenGraph_le ω hOpen, rfl⟩, ha, hb⟩
  have hBack : H₁ ≤ H := by
    intro a b hab
    obtain ⟨hOpen, ha, hb⟩ := masked_edge.mp hab
    exact masked_edge.mpr ⟨hOpen, ha.1, hb.1⟩
  change H.Reachable u a ↔ a ∈ A ∧ H₁.Reachable u a
  constructor
  · rintro ⟨P⟩
    have hAccessible (x : ℤ × ℤ) (hx : x ∈ P.support) : x ∈ A :=
      ⟨masked_support P hu.2 x hx, u, hu, ⟨(P.takeUntil x hx).mapLe hLe⟩⟩
    refine ⟨hAccessible a P.end_mem_support, ⟨P.transfer H₁ ?_⟩⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hAdj := H.mem_edgeSet.mp (P.edges_subset_edgeSet he)
      exact H₁.mem_edgeSet.mpr (masked_edge.mpr
        ⟨(masked_edge.mp hAdj).1, hAccessible x (P.fst_mem_support_of_mem_edges he),
          hAccessible y (P.snd_mem_support_of_mem_edges he)⟩)
  · exact fun h ↦ h.2.mono hBack

private theorem harrisFirstMeet_eq_accessible (region start barrier target : Set (ℤ × ℤ)) :
    let A := harrisPreHitAccessible region start barrier
    harrisFirstMeetEvent region start barrier target =
      if (region ∩ start ∩ target).Nonempty then univ else
        ⋃ u ∈ start ∩ (region \ barrier), ⋃ a ∈ A, ⋃ b ∈ region ∩ target,
          (harrisOpenStripConfig A ⁻¹' gridGraphZ2.bondConnEvent u a) ∩
            {ω | (gridGraphZ2.bondOpenGraph ω).Adj a b} := by
  dsimp only
  unfold harrisFirstMeetEvent
  by_cases h : (region ∩ start ∩ target).Nonempty
  · simp only [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_bondConnEvent, mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨u, hu, a, _, b, hb, hReach, hEdge⟩
      obtain ⟨ha, hp⟩ := (masked_reachable_accessible hu).mp hReach
      exact ⟨u, hu, a, ha, b, hb, hp, hEdge⟩
    · rintro ⟨u, hu, a, ha, b, hb, hReach, hEdge⟩
      exact ⟨u, hu, a, ha.1, b, hb, (masked_reachable_accessible hu).mpr ⟨ha, hReach⟩, hEdge⟩

/-- First entrance is measurable in bonds internal to the deterministically accessible prefix
region and the bonds joining that region to the target. -/
theorem harris_firstMeetEvent_measurable_bondBlock (region start barrier target : Set (ℤ × ℤ)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : HarrisConfig) ↦ ω e)
      (harrisFirstHitBondBlock region start barrier target)]
      (harrisFirstMeetEvent region start barrier target) := by
  let A := harrisPreHitAccessible region start barrier
  let B := harrisFirstHitBondBlock region start barrier target
  let Z : gridGraphZ2.edgeSet → HarrisConfig → Bool := fun e ω ↦ ω e
  let M := TauCeti.Probability.blockSigma Z B
  have hCfg : @Measurable HarrisConfig HarrisConfig M MeasurableSpace.pi
      (harrisOpenStripConfig A) := by
    refine @Measurable.of_eval _ _ _ M _ (harrisOpenStripConfig A) fun e ↦ ?_
    by_cases hEnds : ∀ x ∈ e.val, x ∈ A
    · have heB : e ∈ B := Or.inl hEnds
      have hEval := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) heB
      simpa only [Z, harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
        ite_eq_left hEnds] using hEval
    · simpa only [harrisOpenStripConfig, harrisStripConfig, ite_eq_right hEnds] using
        (measurable_const (a := false) : Measurable[M] (fun _ : HarrisConfig ↦ false))
  have hLast (a b : ℤ × ℤ) (ha : a ∈ A) (hb : b ∈ region ∩ target) :
      MeasurableSet[M] {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj a b} := by
    by_cases hAdj : gridGraphZ2.Adj a b
    · let e : gridGraphZ2.edgeSet := ⟨s(a, b), gridGraphZ2.mem_edgeSet.mpr hAdj⟩
      have heB : e ∈ B := Or.inr
        ⟨⟨a, Sym2.mem_mk_left _ _, ha⟩, ⟨b, Sym2.mem_mk_right _ _, hb⟩⟩
      have hEval := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) heB
      simp only [bondOpenGraph_adj, hAdj, exists_true_left]
      exact (measurableSet_singleton true).preimage hEval
    · have hEmpty : {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj a b} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hAdj (gridGraphZ2.bondOpenGraph_le ω hω)
      rw [hEmpty]
      exact MeasurableSet.empty
  change MeasurableSet[M] (harrisFirstMeetEvent region start barrier target)
  rw [harrisFirstMeet_eq_accessible]
  split
  · exact MeasurableSet.univ
  · exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦
        MeasurableSet.biUnion (Set.to_countable _) fun b hb ↦
          ((gridGraphZ2.measurableSet_bondConnEvent u a).preimage hCfg).inter (hLast a b ha hb)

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
  let μ := gridGraphZ2.bondMeasure p
  let lower : Set (ℤ × ℤ) := {x | x ∈ P.support}
  let B := harrisFixedBarrierBondBlock m n lower
  let F := harrisFixedBarrierHit m n lower lower
  let Z : gridGraphZ2.edgeSet → HarrisConfig → Bool := fun e ω ↦ ω e
  have hF : MeasurableSet[TauCeti.Probability.blockSigma Z B] F :=
    harris_firstMeetEvent_measurable_bondBlock _ _ _ _
  have hInd := TauCeti.Probability.indep_blockSigma_of_disjoint (Z := Z)
    (iIndepFun_eval_bernoulliProdMeasure (fun _ : gridGraphZ2.edgeSet ↦ p))
    (fun e ↦ measurable_pi_apply e) (disjoint_compl_right : Disjoint B Bᶜ)
  have hProduct : μ (F ∩ E) = μ F * μ E :=
    (hInd.indepSet_of_measurableSet hF hE).measure_inter_eq_mul
  have hHit : μ (harrisOpenRectangleCrossing m (2 * n)) ≤ 2 * μ F :=
    harris_fixedBarrier_hit_lower_bound p m n hn hnm P ha hb hP
  change μ _ * μ E ≤ 2 * μ (F ∩ E)
  rw [hProduct, ← mul_assoc]
  exact mul_le_mul' hHit le_rfl

end Coelestis.CriticalPhenomena
