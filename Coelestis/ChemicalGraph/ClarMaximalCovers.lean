import Conjectures.ZZUnimodality.HexagonalSystems.HexSystem
import Mathlib.Tactic.NormNum

/-!
# CG-16 · Maximum Clar covers and residual sextet promotion

The maximum sextet count is taken over actual face/dimer covers of
the hexagonal system. It is the ZZ degree, and the top
coefficient counts the covers with that many sextets. Moreover,
if the residual dimer matching of a Clar cover internally covers one
additional whole hexagon, those dimers can be replaced by a sextet.
A cover of maximum cardinality therefore excludes every such promotion.
If no cover exists, the supremum is 0 and the ZZ polynomial is zero.
Its natural degree is 0 by convention and its leading coefficient is 0.
-/
namespace Coelestis.ChemicalGraph

open ZZUnimodality Finset Polynomial

/-- Supremum of the sextet counts, or 0 when there are no Clar covers. -/
noncomputable def clarNumber (H : Finset Cell) : ℕ :=
  (clarCovers H).sup fun p ↦ p.1.card

/-- The ZZ natural degree and leading coefficient give the maximum sextet
count and its multiplicity, with both zero when no cover exists. -/
theorem clar_top_covers (H : Finset Cell) :
    (zzPoly H).natDegree = clarNumber H ∧
    (zzPoly H).leadingCoeff =
      ((clarCovers H).filter (fun p ↦ p.1.card = clarNumber H)).card := by
  classical
  have hDeg : (zzPoly H).natDegree = clarNumber H := by
    apply le_antisymm
    · by_contra hn
      have hlt := Nat.lt_of_not_ge hn
      have hEmpty : ((clarCovers H).filter (fun p ↦ p.1.card = (zzPoly H).natDegree)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hh, hc⟩ := mem_filter.mp hp
        exact (Nat.not_le_of_lt hlt) (hc ▸ le_sup (f := fun q ↦ q.1.card) hh)
      have hZero : (zzPoly H).coeff (zzPoly H).natDegree = 0 := by
        rw [zzPoly_coeff, hEmpty, card_empty]
      have hZ : zzPoly H = 0 := by
        by_contra hNZ
        exact (leadingCoeff_ne_zero.mpr hNZ) hZero
      simp [hZ] at hlt
    · apply Finset.sup_le_iff.mpr
      intro p hp
      apply le_natDegree_of_ne_zero
      rw [zzPoly_coeff]
      have hmem : p ∈ ((clarCovers H).filter (fun q ↦ q.1.card = p.1.card)) :=
        mem_filter.mpr ⟨hp, rfl⟩
      exact (card_pos.mpr ⟨p, hmem⟩).ne'
  exact ⟨hDeg, by rw [leadingCoeff, hDeg, zzPoly_coeff]⟩

/-- Replacing all matching edges covering one unselected hexagon by a
sextet preserves the cover. The assumption on the endpoint union
ensures that no deleted edge leaves an uncovered external vertex. -/
theorem promote_clar_sextet {H S : Finset Cell} {M D : Finset Edge} {c : Cell}
    (hCover : IsClarCover H S M) (hCH : c ∈ H) (hCS : c ∉ S)
    (hD : D ⊆ M) (hEnds : D.biUnion Sym2.toFinset = faceVerts c) :
    IsClarCover H (insert c S) (M \ D) := by
  classical
  obtain ⟨hS, hM, hSS, hMM, hSM, hCover⟩ := hCover
  have hOldNew : Disjoint (verts S) (faceVerts c) := by
    rw [← hEnds]
    exact hSM.mono_right (biUnion_subset_biUnion_of_subset_left _ hD)
  have hNewRest : Disjoint (faceVerts c) ((M \ D).biUnion Sym2.toFinset) := by
    rw [← hEnds]
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    obtain ⟨f, hf, hvf⟩ := mem_biUnion.mp hv'
    obtain ⟨hfM, hfD⟩ := mem_sdiff.mp hf
    have hef : e ≠ f := fun h ↦ hfD (h ▸ he)
    exact Finset.disjoint_left.mp (hMM (hD he) hfM hef) hve hvf
  have hRest : ((M \ D).biUnion Sym2.toFinset) ⊆ M.biUnion Sym2.toFinset :=
    biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  refine ⟨insert_subset hCH hS, sdiff_subset.trans hM, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hOldNew.symm.mono_right (subset_biUnion_of_mem faceVerts hb)
    · rcases hb with rfl | hb
      · exact hOldNew.mono_left (subset_biUnion_of_mem faceVerts ha)
      · exact hSS ha hb hab
  · intro e he f hf hef
    exact hMM (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1 hef
  · rw [verts, biUnion_insert]
    exact disjoint_union_left.mpr ⟨hNewRest, hSM.mono_right hRest⟩
  · have hSplit : D ∪ (M \ D) = M := by
      ext e
      by_cases h : e ∈ D
      · simp [h, hD h]
      · simp [h]
    rw [verts, biUnion_insert, ← hEnds, union_assoc, union_left_comm,
      ← union_biUnion, hSplit]
    exact hCover

/-- A maximum Clar cover has no residual dimer set covering all
vertices of a new hexagon and only those vertices. -/
theorem maximal_clar_no_promotion {H S : Finset Cell} {M D : Finset Edge} {c : Cell}
    (hCover : IsClarCover H S M) (hMax : S.card = clarNumber H)
    (hCH : c ∈ H) (hCS : c ∉ S) (hD : D ⊆ M) :
    D.biUnion Sym2.toFinset ≠ faceVerts c := by
  intro hEnds
  have hp : (insert c S, M \ D) ∈ clarCovers H :=
    mem_clarCovers.mpr (promote_clar_sextet hCover hCH hCS hD hEnds)
  have hc := Finset.le_sup (f := fun p : Finset Cell × Finset Edge ↦ p.1.card) hp
  change (insert c S).card ≤ clarNumber H at hc
  rw [card_insert_of_notMem hCS, hMax] at hc
  omega

end Coelestis.ChemicalGraph
