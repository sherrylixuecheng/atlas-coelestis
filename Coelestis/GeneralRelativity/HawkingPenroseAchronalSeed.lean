import Mathlib.Order.Zorn
import Mathlib.Topology.Separation.Hausdorff

/-!
# GR-14 · An achronal seed with the same future horismos

In the causal-relation formulation, let the causal relation be reflexive
and transitive with closed point-pasts, and the chronological relation be
irreflexive with open point-futures and satisfy causal-then-timelike
push-up. Given a nonempty compact set (P) in a Hausdorff space, take its
points outside its chronological future. Compactness of the point-past
intersections supplies a lower bound for each causal chain in (P).
Zorn's lemma then gives a causally minimal predecessor in (P) of each
point. These predecessors preserve the causal and chronological futures
when restricting to the achronal seed. In particular, compactness of the
original horismos transfers to the seed. The closed-past hypothesis is a
separate causal assumption, and no geodesic incompleteness is asserted.

Catalogue ID: GR-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Set

namespace Coelestis.GeneralRelativity

/-- Future of a set with respect to the specified causal or chronological relation. -/
def hawkingPenroseFuture {M : Type*} (rel : M → M → Prop) (P : Set M) : Set M :=
  {q | ∃ p ∈ P, rel p q}

theorem hawking_penrose_achronal_seed {M : Type*} [TopologicalSpace M] [T2Space M]
    (causal chronological : M → M → Prop)
    (hRefl : ∀ x, causal x x)
    (hTrans : ∀ {x y z}, causal x y → causal y z → causal x z)
    (hChronCausal : ∀ {x y}, chronological x y → causal x y)
    (hChronIrrefl : ∀ x, ¬chronological x x)
    (hPushUp : ∀ {x y z}, causal x y → chronological y z → chronological x z)
    (hPastClosed : ∀ y, IsClosed {x | causal x y})
    (hFutureOpen : ∀ x, IsOpen {y | chronological x y})
    {P : Set M} (hP : IsCompact P) (hNonempty : P.Nonempty) :
    let S := P \ hawkingPenroseFuture chronological P
    S.Nonempty ∧ IsCompact S ∧ (∀ x ∈ S, ∀ y ∈ S, ¬chronological x y) ∧
      hawkingPenroseFuture causal S \ hawkingPenroseFuture chronological S =
        hawkingPenroseFuture causal P \ hawkingPenroseFuture chronological P := by
  classical
  let _ : Preorder M :=
    { le := causal
      le_refl := hRefl
      le_trans := fun _ _ _ => hTrans }
  let S := P \ hawkingPenroseFuture chronological P
  have predecessor (p : M) (hp : p ∈ P) : ∃ m ∈ S, causal m p := by
    have lowerBound (c : Set M) (hcP : c ⊆ P) (hc : IsChain (· ≥ ·) c)
        (y : M) (hy : y ∈ c) : ∃ z ∈ P, ∀ q ∈ c, z ≤ q := by
      let _ : Nonempty c := ⟨⟨y, hy⟩⟩
      let past (q : c) : Set M := P ∩ {z | causal z q}
      have hClosed (q : c) : IsClosed (past q) :=
        hP.isClosed.inter (hPastClosed q)
      have hDirected : Directed (· ⊇ ·) past := by
        intro a b
        rcases hc.total b.property a.property with hab | hba
        · exact ⟨a, Subset.rfl, fun z hz => ⟨hz.1, hTrans hz.2 hab⟩⟩
        · exact ⟨b, (fun z hz => ⟨hz.1, hTrans hz.2 hba⟩), Subset.rfl⟩
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        past hDirected (fun q => ⟨q, hcP q.property, hRefl q⟩)
        (fun q => hP.inter_right (hPastClosed q)) hClosed
      have hzPast (q : c) : z ∈ past q := mem_iInter.mp hz q
      exact ⟨z, (hzPast ⟨y, hy⟩).1, fun q hq => (hzPast ⟨q, hq⟩).2⟩
    obtain ⟨m, hmp, hm, hmMin⟩ := zorn_ge_nonempty₀ P lowerBound p hp
    refine ⟨m, ⟨hm, ?_⟩, hmp⟩
    rintro ⟨q, hq, hqm⟩
    exact hChronIrrefl m (hPushUp (hmMin hq (hChronCausal hqm)) hqm)
  have hOpen : IsOpen (hawkingPenroseFuture chronological P) := by
    rw [show hawkingPenroseFuture chronological P = ⋃ x ∈ P, {y | chronological x y} by
      ext y
      simp [hawkingPenroseFuture]]
    exact isOpen_biUnion fun x _ => hFutureOpen x
  have hCausalFuture : hawkingPenroseFuture causal S = hawkingPenroseFuture causal P := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp.1, hpq⟩
    · rintro ⟨p, hp, hpq⟩
      obtain ⟨m, hm, hmp⟩ := predecessor p hp
      exact ⟨m, hm, hTrans hmp hpq⟩
  have hChronFuture :
      hawkingPenroseFuture chronological S = hawkingPenroseFuture chronological P := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp.1, hpq⟩
    · rintro ⟨p, hp, hpq⟩
      obtain ⟨m, hm, hmp⟩ := predecessor p hp
      exact ⟨m, hm, hPushUp hmp hpq⟩
  obtain ⟨p, hp⟩ := hNonempty
  obtain ⟨m, hm, _⟩ := predecessor p hp
  change S.Nonempty ∧ IsCompact S ∧ (∀ x ∈ S, ∀ y ∈ S, ¬chronological x y) ∧ _
  refine ⟨⟨m, hm⟩, hP.diff hOpen, ?_, ?_⟩
  · exact fun x hx y hy hxy => hy.2 ⟨x, hx.1, hxy⟩
  · rw [hCausalFuture, hChronFuture]

end Coelestis.GeneralRelativity
