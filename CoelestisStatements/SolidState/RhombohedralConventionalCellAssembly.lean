import CoelestisStatements.SolidState.TrigonalConventionalNormalizationAssembly
import CoelestisStatements.SolidState.PrimitiveHexagonalHolohedry
import CoelestisStatements.SolidState.CubicHolohedryConventionalCell

/-!
# Rhombohedral centring from an actual order-12 lattice holohedry (SS-11)

Central inversion leaves two order-12 representatives, each with a threefold
rotation in hexagonal coordinates. Real-to-tripled normalization gives P or
R centring. A primitive grid would support all 24 integral isometries of its
positive primitive hexagonal Gram form, which lift to the actual lattice.
Thus only the two R-centred orientations remain.

The Bravais-type and point-group terminology refers to `bravais1850systemes`
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) in the catalogue bibliography.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Place a reference hexagonal coordinate triple in a Cartesian orthonormal frame. -/
noncomputable def rhombohedralHexFramePoint (P : M3) (p : ℝ × ℝ × ℝ) : E3 :=
  (cartesianBasis).equivFun.symm (Pᵀ *ᵥ (cpgHexBasis *ᵥ ![p.1, p.2.1, p.2.2]))

/-- An actual rank-three lattice with 12 isometries is R-centred in a conventional hexagonal
frame, with either sign of the centring orientation. -/
theorem rhombohedral_conventional_cell_of_order12 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12) :
    ∃ (P : M3) (u v c : ℝ) (s : ℤ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧ (s = 1 ∨ s = -1) ∧
      (Submodule.span ℤ (Set.range b) : Set E3) =
        (fun p : HexTriple => rhombohedralHexFramePoint P (trigonalTripleCoordinates u v c p)) ''
          hexCentered s := by
  sorry

end Coelestis.SolidState
