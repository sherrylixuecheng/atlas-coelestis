import Coelestis.CriticalPhenomena.HarrisStripNormalization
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

private theorem mem_firstMeet {region start barrier target : Set (ℤ × ℤ)} {ω : HarrisConfig} :
    ω ∈ harrisFirstMeetEvent region start barrier target ↔
      (region ∩ start ∩ target).Nonempty ∨
        ∃ u ∈ start ∩ (region \ barrier), ∃ a ∈ region \ barrier, ∃ b ∈ region ∩ target,
          (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (region \ barrier) ω)).Reachable u a ∧
            (gridGraphZ2.bondOpenGraph ω).Adj a b := by
  by_cases h : (region ∩ start ∩ target).Nonempty
  · simp [harrisFirstMeetEvent, h]
  · rw [harrisFirstMeetEvent, ite_eq_right h, or_iff_right h]
    constructor
    · intro hω
      obtain ⟨u, hω⟩ := mem_iUnion.mp hω
      obtain ⟨hu, hω⟩ := mem_iUnion.mp hω
      obtain ⟨a, hω⟩ := mem_iUnion.mp hω
      obtain ⟨ha, hω⟩ := mem_iUnion.mp hω
      obtain ⟨b, hω⟩ := mem_iUnion.mp hω
      obtain ⟨hb, hω⟩ := mem_iUnion.mp hω
      exact ⟨u, hu, a, ha, b, hb, hω.1, hω.2⟩
    · rintro ⟨u, hu, a, ha, b, hb, hPath, hEdge⟩
      exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu, mem_iUnion.mpr ⟨a,
        mem_iUnion.mpr ⟨ha, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, hPath, hEdge⟩⟩⟩⟩⟩⟩

private theorem firstMeet_measurable (region start barrier target : Set (ℤ × ℤ)) :
    MeasurableSet (harrisFirstMeetEvent region start barrier target) := by
  have hCfg : Measurable (harrisOpenStripConfig (region \ barrier)) :=
    Measurable.of_eval fun e ↦ by
      by_cases h : ∀ x ∈ e.val, x ∈ region \ barrier
      · simpa only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply,
          ite_eq_left h] using measurable_pi_apply e
      · simpa only [harrisOpenStripConfig, harrisStripConfig, ite_eq_right h] using
          (measurable_const (a := false) : Measurable (fun _ : HarrisConfig ↦ false))
  unfold harrisFirstMeetEvent
  split
  · exact MeasurableSet.univ
  · exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦
        MeasurableSet.biUnion (Set.to_countable _) fun b _ ↦
          ((gridGraphZ2.measurableSet_bondConnEvent u a).preimage hCfg).inter
            (measurableSet_harrisOpenAdj a b)

private theorem mask_adj_iff {region : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ} :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Adj u v ↔
      (gridGraphZ2.bondOpenGraph ω).Adj u v ∧ u ∈ region ∧ v ∈ region := by
  simp only [bondOpenGraph_adj, harrisOpenStripConfig, harrisStripConfig,
    MeasurableEquiv.apply_symm_apply, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h, hOpen⟩
    split at hOpen
    · exact ⟨⟨h, hOpen⟩, ‹u ∈ region ∧ v ∈ region›⟩
    · contradiction
  · rintro ⟨⟨h, hOpen⟩, hu, hv⟩
    exact ⟨h, by simpa only [ite_eq_left (And.intro hu hv)] using hOpen⟩

private theorem mask_walk_support {region : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Walk u v)
    (hu : u ∈ region) : ∀ x ∈ P.support, x ∈ region := by
  induction P with
  | nil => simpa
  | cons hadj _ ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun heq ↦ heq ▸ hu) (ih (mask_adj_iff.mp hadj).2.2 x)

private def barrierPull (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) : HarrisConfig :=
  fun a ↦ ω (e.toHom.mapEdgeSet a)

private theorem barrierPull_adj (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) (u v : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph ω).Adj (e u) (e v) ↔
      (gridGraphZ2.bondOpenGraph (barrierPull e ω)).Adj u v := by
  simp only [bondOpenGraph_adj]
  exact ⟨fun ⟨h, hω⟩ ↦ ⟨e.map_adj_iff.mp h, hω⟩, fun ⟨h, hω⟩ ↦ ⟨e.map_adj_iff.mpr h, hω⟩⟩

private def barrierMaskIso (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig)
    {region region' : Set (ℤ × ℤ)} (hr : ∀ x, e x ∈ region' ↔ x ∈ region) :
    gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region (barrierPull e ω)) ≃g
      gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω)).Adj (e u) (e v) ↔
      (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region (barrierPull e ω))).Adj u v
    simp only [mask_adj_iff, barrierPull_adj, hr]

private theorem firstMeet_preimage (e : gridGraphZ2 ≃g gridGraphZ2)
    {region start barrier target region' start' barrier' target' : Set (ℤ × ℤ)}
    (hr : ∀ x, e x ∈ region' ↔ x ∈ region) (hs : ∀ x, e x ∈ start' ↔ x ∈ start)
    (hb : ∀ x, e x ∈ barrier' ↔ x ∈ barrier) (ht : ∀ x, e x ∈ target' ↔ x ∈ target) :
    barrierPull e ⁻¹' harrisFirstMeetEvent region start barrier target =
      harrisFirstMeetEvent region' start' barrier' target' := by
  have hrb (x) : e x ∈ region' \ barrier' ↔ x ∈ region \ barrier := by
    simp only [mem_sdiff, hr x, hb x]
  have hStart (x) : e x ∈ start' ∩ (region' \ barrier') ↔ x ∈ start ∩ (region \ barrier) := by
    simp only [mem_inter_iff, hs x, hrb x]
  have hTarget (x) : e x ∈ region' ∩ target' ↔ x ∈ region ∩ target := by
    simp only [mem_inter_iff, hr x, ht x]
  have hInitial (x) : e x ∈ region' ∩ start' ∩ target' ↔ x ∈ region ∩ start ∩ target := by
    simp only [mem_inter_iff, hr x, hs x, ht x]
  ext ω
  simp only [mem_preimage, mem_firstMeet]
  let f := barrierMaskIso e ω hrb
  constructor
  · rintro (⟨x, hx⟩ | ⟨u, hu, a, ha, b, hbt, hPath, hEdge⟩)
    · exact Or.inl ⟨e x, (hInitial x).mpr hx⟩
    · exact Or.inr ⟨e u, (hStart u).mpr hu, e a, (hrb a).mpr ha, e b, (hTarget b).mpr hbt,
        f.reachable_iff.mpr hPath, (barrierPull_adj e ω a b).mpr hEdge⟩
  · rintro (⟨x, hx⟩ | ⟨u, hu, a, ha, b, hbt, hPath, hEdge⟩)
    · obtain ⟨y, rfl⟩ := e.surjective x
      exact Or.inl ⟨y, (hInitial y).mp hx⟩
    · obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      exact Or.inr ⟨u, (hStart u).mp hu, a, (hrb a).mp ha, b, (hTarget b).mp hbt,
        f.reachable_iff.mp hPath, (barrierPull_adj e ω a b).mp hEdge⟩

private theorem heightReflection_apply (n : ℤ) (u : ℤ × ℤ) :
    harrisHeightReflection n u = (u.1, 2 * n - u.2) := by
  change (u.1 + 0, -u.2 + 2 * n) = _
  simp only [add_zero]
  congr 1
  omega

private theorem heightReflection_involutive (n : ℤ) :
    Function.Involutive (harrisHeightReflection n) := by
  intro x
  rw [heightReflection_apply, heightReflection_apply]
  ext <;> simp

/-- The two first-entrance events at a deterministic barrier and its reflection have equal probability. -/
theorem harris_fixedBarrier_hits_equal (p : unitInterval) (m n : ℤ) (lower : Set (ℤ × ℤ)) :
    gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n lower lower) =
      gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n lower (harrisHeightReflection n '' lower)) := by
  let e := harrisHeightReflection n
  let region : Set (ℤ × ℤ) := {u | 0 ≤ u.1 ∧ u.1 ≤ m ∧ 0 ≤ u.2 ∧ u.2 ≤ 2 * n}
  let start : Set (ℤ × ℤ) := {u | u.1 = m}
  have hMem (x : ℤ × ℤ) : e x ∈ e '' lower ↔ x ∈ lower := by
    exact ⟨fun ⟨y, hy, he⟩ ↦ e.injective he ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hFlip (x : ℤ × ℤ) : e x ∈ lower ↔ x ∈ e '' lower := by
    rw [← hMem (e x), heightReflection_involutive n x]
  have hRegion (x : ℤ × ℤ) : e x ∈ region ↔ x ∈ region := by
    simp only [e, heightReflection_apply, region, mem_ofPred_eq]
    omega
  have hStart (x : ℤ × ℤ) : e x ∈ start ↔ x ∈ start := by
    simp only [e, heightReflection_apply, start, mem_ofPred_eq]
  have hBarrier (x : ℤ × ℤ) : e x ∈ lower ∪ e '' lower ↔ x ∈ lower ∪ e '' lower := by
    simp only [mem_union, hMem, hFlip, or_comm]
  have hPre := firstMeet_preimage e hRegion hStart hBarrier hMem
  change gridGraphZ2.bondMeasure p (harrisFirstMeetEvent region start (lower ∪ e '' lower) lower) =
    gridGraphZ2.bondMeasure p (harrisFirstMeetEvent region start (lower ∪ e '' lower) (e '' lower))
  have hMeas : Measurable (barrierPull e) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (e.toHom.mapEdgeSet a)
  have hMap : (gridGraphZ2.bondMeasure p).map (barrierPull e) = gridGraphZ2.bondMeasure p := by
    rw [SimpleGraph.bondMeasure_def]
    exact map_precomp_bernoulliHomMeasure (Hom.mapEdgeSet.injective e.toHom e.injective) p
  rw [← hPre, ← Measure.map_apply hMeas (firstMeet_measurable _ _ _ _), hMap]

private theorem firstMeet_of_crossing_intersection
    {region start barrier : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Walk u v)
    (hu : u ∈ region ∩ start) (hHit : ∃ x ∈ P.support, x ∈ barrier) :
    ∃ b ∈ barrier, ω ∈ harrisFirstMeetEvent region start barrier {b} := by
  classical
  by_cases hInitial : u ∈ barrier
  · exact ⟨u, hInitial, mem_firstMeet.mpr (Or.inl ⟨u, hu, rfl⟩)⟩
  obtain ⟨x, hx, hxB⟩ := hHit
  obtain ⟨a, b, hb, hab, he, Q, hAvoid, hSub, _⟩ :=
    bk_walk_first_hit (S := barrier) (P.takeUntil x hx) hInitial hxB
  have hRegion := mask_walk_support P hu.1
  have hPrefix (z : ℤ × ℤ) (hz : z ∈ Q.support) : z ∈ region \ barrier :=
    ⟨hRegion z (P.support_takeUntil_subset_support hx (hSub z hz)), hAvoid z hz⟩
  have hbRegion := hRegion b
    (P.support_takeUntil_subset_support hx ((P.takeUntil x hx).snd_mem_support_of_mem_edges he))
  have hTransfer : ∀ k ∈ Q.edges, k ∈
      (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (region \ barrier) ω)).edgeSet := by
    intro k hk
    induction k using Sym2.ind with
    | _ y z =>
      have hadj := (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).mem_edgeSet.mp
        (Q.edges_subset_edgeSet hk)
      have hOpen := (mask_adj_iff.mp hadj).1
      exact (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (region \ barrier) ω)).mem_edgeSet.mpr
        (mask_adj_iff.mpr ⟨hOpen, hPrefix y (Q.fst_mem_support_of_mem_edges hk),
          hPrefix z (Q.snd_mem_support_of_mem_edges hk)⟩)
  exact ⟨b, hb, mem_firstMeet.mpr (Or.inr ⟨u, ⟨hu.2, hu.1, hInitial⟩,
    a, hPrefix a Q.end_mem_support, b, ⟨hbRegion, rfl⟩,
    ⟨Q.transfer _ hTransfer⟩, (mask_adj_iff.mp hab).1⟩)⟩

private theorem firstMeet_target_mono {region start barrier S T : Set (ℤ × ℤ)}
    (hST : S ⊆ T) : harrisFirstMeetEvent region start barrier S ⊆
      harrisFirstMeetEvent region start barrier T := by
  intro ω h
  rcases mem_firstMeet.mp h with ⟨u, hu, huS⟩ | ⟨u, hu, a, ha, b, hb, hp, he⟩
  · exact mem_firstMeet.mpr (Or.inl ⟨u, hu, hST huS⟩)
  · exact mem_firstMeet.mpr (Or.inr ⟨u, hu, a, ha, b, ⟨hb.1, hST hb.2⟩, hp, he⟩)

/-- Every open horizontal crossing reaches either the lower fixed walk or its reflection first. -/
theorem harris_fixedBarrier_crossing_subset_hits (m n : ℤ) (hn : 0 ≤ n) (hnm : n ≤ m)
    {a b : ℤ × ℤ} (P : gridGraphZ2.Walk a b) (ha : a.2 = 0) (hb : b.2 = n)
    (hP : ∀ u ∈ P.support, 0 ≤ u.1 ∧ u.1 ≤ n ∧ 0 ≤ u.2 ∧ u.2 ≤ n) :
    let lower : Set (ℤ × ℤ) := {x | x ∈ P.support}
    harrisOpenRectangleCrossing m (2 * n) ⊆
      harrisFixedBarrierHit m n lower lower ∪
        harrisFixedBarrierHit m n lower (harrisHeightReflection n '' lower) := by
  dsimp only
  let e := harrisHeightReflection n
  let lower : Set (ℤ × ℤ) := {x | x ∈ P.support}
  let region : Set (ℤ × ℤ) := {u | 0 ≤ u.1 ∧ u.1 ≤ m ∧ 0 ≤ u.2 ∧ u.2 ≤ 2 * n}
  have hDouble : n ≤ 2 * n := by linarith only [hn]
  have hFix : e b = b := by
    rw [show e b = (b.1, 2 * n - b.2) from heightReflection_apply n b]
    apply Prod.ext
    · rfl
    · change 2 * n - b.2 = b.2
      omega
  let Q := (P.reverse.map e.toHom).copy hFix rfl
  let D := P.append Q
  have hSupport {x : ℤ × ℤ} (hx : x ∈ D.support) : x ∈ lower ∪ e '' lower := by
    change x ∈ (P.append Q).support at hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hl | hu
    · exact Or.inl hl
    · have hu' : x ∈ P.support.map e.toHom := by
        simpa only [Q, Walk.support_copy, Walk.support_map, Walk.support_reverse,
          List.map_reverse, List.mem_reverse] using hu
      exact Or.inr (List.mem_map.mp hu')
  have hD (x : ℤ × ℤ) (hx : x ∈ D.support) : x ∈ region := by
    rcases hSupport hx with hx | ⟨y, hy, rfl⟩
    · have := hP x hx
      exact ⟨this.1, this.2.1.trans hnm, this.2.2.1, this.2.2.2.trans hDouble⟩
    · have hy' := hP y hy
      change e y ∈ region
      rw [show e y = (y.1, 2 * n - y.2) from heightReflection_apply n y]
      exact ⟨hy'.1, hy'.2.1.trans hnm, by dsimp; omega, by dsimp; omega⟩
  intro ω hω
  obtain ⟨u, hu, hu₀, v, hv, hvm, ⟨W⟩⟩ := hω
  have hGraph : gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω) ≤ gridGraphZ2 :=
    gridGraphZ2.bondOpenGraph_le _
  have hW (z : ℤ × ℤ) (hz : z ∈ (W.mapLe hGraph).support) : z ∈ region := by
    rw [Walk.support_mapLe_eq_support] at hz
    exact mask_walk_support W hu z hz
  have hea : (e a).2 = 2 * n := by
    simp only [e, heightReflection_apply, ha, sub_zero]
  obtain ⟨z, hzW, hzD⟩ := harris_rectangle_walks_share_vertex 0 m 0 (2 * n)
    (W.mapLe hGraph) D hu₀ hvm ha hea hW hD
  rw [Walk.support_mapLe_eq_support] at hzW
  obtain ⟨c, hc, hHit⟩ := firstMeet_of_crossing_intersection
    (start := {x | x.1 = m}) (barrier := lower ∪ e '' lower) W.reverse ⟨hv, hvm⟩
    ⟨z, by simpa only [Walk.support_reverse, List.mem_reverse] using hzW, hSupport hzD⟩
  rcases hc with hc | hc
  · exact Or.inl (firstMeet_target_mono (singleton_subset_iff.mpr hc) hHit)
  · exact Or.inr (firstMeet_target_mono (singleton_subset_iff.mpr hc) hHit)

/-- First entrance at the lower fixed barrier has probability at least half the horizontal
crossing probability, expressed by doubling the first-entrance probability. -/
theorem harris_fixedBarrier_hit_lower_bound (p : unitInterval) (m n : ℤ) (hn : 0 ≤ n) (hnm : n ≤ m)
    {a b : ℤ × ℤ} (P : gridGraphZ2.Walk a b) (ha : a.2 = 0) (hb : b.2 = n)
    (hP : ∀ u ∈ P.support, 0 ≤ u.1 ∧ u.1 ≤ n ∧ 0 ≤ u.2 ∧ u.2 ≤ n) :
    gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing m (2 * n)) ≤
      2 * gridGraphZ2.bondMeasure p (harrisFixedBarrierHit m n {x | x ∈ P.support} {x | x ∈ P.support}) := by
  have hCov := harris_fixedBarrier_crossing_subset_hits m n hn hnm P ha hb hP
  exact (measure_mono hCov).trans (by
    grw [measure_union_le, ← harris_fixedBarrier_hits_equal, two_mul])

end Coelestis.CriticalPhenomena
