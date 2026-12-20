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
  sorry

end Coelestis.GeneralRelativity
