import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm

/-!
# Finite alkane isomer enumeration (CG-11)

In Cayley's carbon-skeleton model, a saturated acyclic hydrocarbon is represented by an
unrooted tree whose vertices are carbon atoms. For each vertex, the number of attached
hydrogens is determined by the carbon degree, so the maximum degree is four. Carbon labels
carry no chemical information. The model counts constitutional isomers and omits stereochemistry.

The symmetric group acts on degree-bounded trees on `Fin n` by relabelling. Its orbits are
exactly graph-isomorphism classes. Burnside's lemma computes the number of classes as the sum of
fixed labelled skeleton counts divided by `n!`. This is an exact finite sum over permutations.
Cayley's historical generating-function calculation is outside this formulation.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open scoped BigOperators

/-- A carbon skeleton with labelled vertices and valence at most four. -/
def AlkaneSkeleton (n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, Nat.card (G.neighborSet v) ≤ 4}

instance (n : ℕ) : Finite (AlkaneSkeleton n) :=
  inferInstanceAs (Finite {G : SimpleGraph (Fin n) //
    G.IsTree ∧ ∀ v, Nat.card (G.neighborSet v) ≤ 4})

/-- Relabel a carbon skeleton by a permutation. -/
instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (AlkaneSkeleton n) where
  smul σ G := by
    let e := SimpleGraph.Iso.comap σ.symm G.val
    refine ⟨G.val.comap σ.symm, e.isTree_iff.mpr G.property.1, ?_⟩
    intro v
    rw [Nat.card_congr (e.mapNeighborSet v)]
    exact G.property.2 (σ.symm v)
  one_smul G := by
    apply Subtype.ext
    apply SimpleGraph.ext
    rfl
  mul_smul σ τ G := by
    apply Subtype.ext
    apply SimpleGraph.ext
    rfl

/-- Constitutional isomers in the carbon-skeleton model. -/
abbrev AlkaneIsomer (n : ℕ) :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (AlkaneSkeleton n))

/-- CG-11.1. Relabelling orbits identify exactly the isomorphic carbon skeletons. -/
theorem alkaneSameIsomer_iff_iso {n : ℕ} (G H : AlkaneSkeleton n) :
    (Quotient.mk'' G : AlkaneIsomer n) = Quotient.mk'' H ↔
      Nonempty (G.val ≃g H.val) := by
  sorry

/-- CG-11.2. Burnside's finite enumeration of the constitutional isomers with `n` carbons. -/
theorem alkaneIsomerCount_eq_sum_fixedBy_div_factorial (n : ℕ) :
    Nat.card (AlkaneIsomer n) =
      (∑ σ : Equiv.Perm (Fin n), Nat.card (MulAction.fixedBy (AlkaneSkeleton n) σ)) /
        Nat.factorial n := by
  sorry

end Coelestis.ChemicalGraph
