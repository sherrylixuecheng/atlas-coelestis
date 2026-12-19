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
  sorry

/-- Replacing all matching edges covering one unselected hexagon by a
sextet preserves the cover. The assumption on the endpoint union
ensures that no deleted edge leaves an uncovered external vertex. -/
theorem promote_clar_sextet {H S : Finset Cell} {M D : Finset Edge} {c : Cell}
    (hCover : IsClarCover H S M) (hCH : c ∈ H) (hCS : c ∉ S)
    (hD : D ⊆ M) (hEnds : D.biUnion Sym2.toFinset = faceVerts c) :
    IsClarCover H (insert c S) (M \ D) := by
  sorry

/-- A maximum Clar cover has no residual dimer set covering all
vertices of a new hexagon and only those vertices. -/
theorem maximal_clar_no_promotion {H S : Finset Cell} {M D : Finset Edge} {c : Cell}
    (hCover : IsClarCover H S M) (hMax : S.card = clarNumber H)
    (hCH : c ∈ H) (hCS : c ∉ S) (hD : D ⊆ M) :
    D.biUnion Sym2.toFinset ≠ faceVerts c := by
  sorry

end Coelestis.ChemicalGraph
