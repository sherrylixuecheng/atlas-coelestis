import Coelestis.ChemicalGraph.AlkaneEnumeration

/-!
# Checks for alkane enumeration (CG-11)

The one-carbon skeleton is valid and gives one methane constitutional isomer. The four-carbon
path gives a second nonempty test case with carbon–carbon bonds.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

private def methane : AlkaneSkeleton 1 := by
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  intro v
  simp

example : Nat.card (AlkaneIsomer 1) = 1 := by
  let : Subsingleton (AlkaneSkeleton 1) :=
    ⟨fun G H => Subtype.ext (Subsingleton.elim G.val H.val)⟩
  exact Nat.card_of_subsingleton (Quotient.mk'' methane : AlkaneIsomer 1)

example : Nonempty (AlkaneSkeleton 4) := by
  refine ⟨⟨SimpleGraph.pathGraph 4, SimpleGraph.isTree_pathGraph_add_one 3, ?_⟩⟩
  intro v
  calc
    Nat.card ((SimpleGraph.pathGraph 4).neighborSet v) ≤ Nat.card (Fin 4) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 4 := Nat.card_fin 4

end Coelestis.ChemicalGraph
