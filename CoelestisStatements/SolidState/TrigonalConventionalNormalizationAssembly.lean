import CoelestisStatements.SolidState.HexagonalConventionalNormalization
import CoelestisStatements.SolidState.HexagonalTrigonalCentering

/-!
# Tripled hexagonal grid from a discrete threefold-invariant lattice (SS-11)

The pure basal and axial points form a canonical discrete subgroup. The square
of the threefold rotation followed by negation acts as a sixty-degree rotation
on its basal slice, so sixfold normalization supplies its primitive basal and
axial periods. Summing three rotation images gives the triple axial component;
subtracting it from three times the original vector gives the triple basal
component. The resulting integer grid satisfies the hypotheses of the
threefold P/R centring classification.

Catalogue bibliography: Bravais (`bravais1850systemes`) for the lattice types
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic conventions.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Embed integer triples in the threefold-scaled grid of a conventional hexagonal cell.
The primitive basal pair in the reference 120-degree coordinates is `(u,v)`, `(-v,u-v)`. -/
noncomputable def trigonalTripleCoordinates (u v c : ℝ) (p : HexTriple) : ℝ × ℝ × ℝ :=
  (((p.1 : ℝ) * u - p.2.1 * v) / 3, ((p.1 : ℝ) * v + p.2.1 * (u - v)) / 3,
    c * (p.2.2 : ℝ) / 3)

/-- Summing a point and its two nonidentity threefold rotation images gives its triple
axial projection. The triple basal projection also lies in the lattice. -/
theorem hex_threefold_triple_components (N : AddSubgroup (ℝ × ℝ × ℝ))
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x - y, z) ∈ N)
    (x y z : ℝ) (hp : (x, y, z) ∈ N) : (3 * x, 3 * y, 0) ∈ N ∧ (0, 0, 3 * z) ∈ N := by
  sorry

/-- An actual discrete threefold-invariant subgroup with nonzero pure basal and axial
translations admits a primitive or R-centred conventional hexagonal representation. -/
theorem hex_threefold_real_centering (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x - y, z) ∈ N) :
    ∃ u v c : ℝ, 0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧
      ∃ S : Set HexTriple, (S = hexPrimitive ∨ S = hexCentered 1 ∨ S = hexCentered (-1)) ∧
        (N : Set (ℝ × ℝ × ℝ)) = trigonalTripleCoordinates u v c '' S := by
  sorry

end Coelestis.SolidState
