import Coelestis.ChemicalGraph.ClarMaximalCovers

/-! # Benzene has exactly one maximum Clar cover, with one sextet. -/
namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph ZZUnimodality Finset Polynomial

private abbrev H : Finset Cell := {(0,0)}

private theorem benzene_sextet : IsClarCover H H ∅ := by
  simp [IsClarCover]

private theorem benzene_clar_number : clarNumber H = 1 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro p hp
    have hCover : IsClarCover H p.1 p.2 := mem_clarCovers.mp hp
    simpa using card_le_card hCover.1
  · have hCover : (H, ∅) ∈ clarCovers H := mem_clarCovers.mpr benzene_sextet
    unfold clarNumber
    simpa only [card_singleton] using
      (Finset.le_sup (f := fun p : Finset Cell × Finset Edge ↦ p.1.card) hCover)

example : (zzPoly H).natDegree = 1 :=
  (clar_top_covers H).1.trans benzene_clar_number

example : ((clarCovers H).filter (fun p ↦ p.1.card = clarNumber H)).card = 1 := by
  rw [← (clar_top_covers H).2, leadingCoeff, (clar_top_covers H).1, benzene_clar_number,
    zzPoly_benzene]
  simp

private def alternatingDimers : Finset Edge :=
  {side (0, 0) 0, side (0, 0) 2, side (0, 0) 4}

example : IsClarCover H (insert (0, 0) ∅) (alternatingDimers \ alternatingDimers) := by
  apply promote_clar_sextet (D := alternatingDimers) (c := (0, 0))
  · unfold IsClarCover Set.Pairwise
    simp only [Finset.mem_coe]
    decide +kernel
  · simp
  · simp
  · exact Finset.Subset.refl _
  · decide +kernel

end CoelestisTest.ChemicalGraph
