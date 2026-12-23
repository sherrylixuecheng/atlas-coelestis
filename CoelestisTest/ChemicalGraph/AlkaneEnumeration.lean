import Coelestis.ChemicalGraph.AlkaneEnumeration
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Checks for alkane enumeration (CG-11)

The one-carbon skeleton is valid and gives one methane constitutional isomer; through the
Burnside theorem this fixes the fixed-point sum at `n = 1`. The four-carbon path (n-butane
skeleton) is a nonempty case with carbon–carbon bonds, and the isomer/isomorphism theorem
applies to it.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

private def methane : AlkaneSkeleton 1 := by
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  intro v
  simp

private theorem methane_count : Nat.card (AlkaneIsomer 1) = 1 := by
  let : Subsingleton (AlkaneSkeleton 1) :=
    ⟨fun G H => Subtype.ext (Subsingleton.elim G.val H.val)⟩
  exact Nat.card_of_subsingleton (Quotient.mk'' methane : AlkaneIsomer 1)

/-- Known answer through Burnside: the averaged fixed-point count for one carbon is 1. -/
example :
    (∑ σ : Equiv.Perm (Fin 1), Nat.card (MulAction.fixedBy (AlkaneSkeleton 1) σ)) /
      Nat.factorial 1 = 1 := by
  rw [← alkaneIsomerCount_eq_sum_fixedBy_div_factorial]
  exact methane_count

private def butane : AlkaneSkeleton 4 := by
  refine ⟨SimpleGraph.pathGraph 4, SimpleGraph.isTree_pathGraph_add_one 3, ?_⟩
  intro v
  calc
    Nat.card ((SimpleGraph.pathGraph 4).neighborSet v) ≤ Nat.card (Fin 4) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 4 := Nat.card_fin 4

/-- The path skeleton has a carbon–carbon bond. -/
example : butane.val.Adj 0 1 := by
  simp [butane, SimpleGraph.pathGraph_adj]

/-- Witness: the isomer theorem applies to the four-carbon path. -/
example : Nonempty (butane.val ≃g butane.val) :=
  (alkaneSameIsomer_iff_iso butane butane).mp rfl

/-- The isobutane skeleton: the star on four carbons centred at `0`. -/
private def isobutane : AlkaneSkeleton 4 := by
  refine ⟨SimpleGraph.starGraph 0, SimpleGraph.isTree_starGraph 0, ?_⟩
  intro v
  calc
    Nat.card ((SimpleGraph.starGraph (0 : Fin 4)).neighborSet v) ≤ Nat.card (Fin 4) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 4 := Nat.card_fin 4

/-- No carbon of the four-carbon path has three distinct neighbours. -/
private theorem path4_no_branch : ∀ v a b c : Fin 4,
    (SimpleGraph.pathGraph 4).Adj v a → (SimpleGraph.pathGraph 4).Adj v b →
      (SimpleGraph.pathGraph 4).Adj v c → a ≠ b → a ≠ c → b ≠ c → False := by
  simp only [SimpleGraph.pathGraph_adj]
  decide

/-- Non-trivial isomer check: n-butane and isobutane are different constitutional isomers.
Through `alkaneSameIsomer_iff_iso`, equal classes would give a graph isomorphism, which would send
the degree-3 centre of the star to a path vertex with three distinct neighbours. -/
example : (Quotient.mk'' butane : AlkaneIsomer 4) ≠ Quotient.mk'' isobutane := by
  rw [Ne, alkaneSameIsomer_iff_iso]
  rintro ⟨e⟩
  have hAdj (w : Fin 4) (hw : (0 : Fin 4) ≠ w) : butane.val.Adj (e.symm 0) (e.symm w) :=
    e.symm.map_adj_iff.mpr (SimpleGraph.starGraph_center_adj hw)
  exact path4_no_branch (e.symm 0) (e.symm 1) (e.symm 2) (e.symm 3)
    (hAdj 1 (by decide)) (hAdj 2 (by decide)) (hAdj 3 (by decide))
    (e.symm.injective.ne (by decide)) (e.symm.injective.ne (by decide))
    (e.symm.injective.ne (by decide))

end Coelestis.ChemicalGraph
