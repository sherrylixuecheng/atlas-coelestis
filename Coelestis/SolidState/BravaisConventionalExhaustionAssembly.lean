import Coelestis.SolidState.TriclinicConventionalCellAssembly
import Coelestis.SolidState.MonoclinicConventionalCellAssembly
import Coelestis.SolidState.OrthorhombicConventionalCellAssembly
import Coelestis.SolidState.RhombohedralConventionalCellAssembly
import Coelestis.SolidState.TetragonalConventionalCellAssembly
import Coelestis.SolidState.PrimitiveHexagonalConventionalCellAssembly
import Coelestis.SolidState.CubicCenteringClassificationAssembly
import Coelestis.SolidState.SellingHolohedryCount

/-!
# Conventional-cell exhaustion for the seven three-dimensional lattice systems (SS-11)

Selling reduction gives the seven orders. The real-to-conventional-cell
constructions give the primitive triclinic form, the primitive/base-centred
monoclinic forms, the primitive, body-centred, face-centred and base-centred orthorhombic forms,
the R-centred trigonal form, the primitive/body-centred tetragonal forms,
the primitive hexagonal form, and the primitive, body-centred and face-centred cubic forms.
Axis presentations of base centring and the two R orientations are represented
explicitly in their respective constructions.

This is forward exhaustion of conventional possibilities for rank-three
lattices. Arithmetic inequivalence of different centring alternatives and
converse realizations at each indicated holohedry order are separate questions.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V2" => (Fin 2 → ℝ)

/-- Conventional-cell possibilities of a rank-three lattice in each assigned lattice system. -/
def ConventionalCellRealization (b : Module.Basis (Fin 3) ℝ E3) : LatticeSystem → Prop
  | .triclinic =>
      CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 1) ∧
          ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
            ∃ n : Fin 3 → ℤ, x = ∑ i, n i • b i
  | .monoclinic =>
      ∃ (P : M3) (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (S : Set OrthoParity),
          P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < c ∧
          (S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) ∧
          (Submodule.span ℤ (Set.range b) : Set E3) = monoclinicPlacedPoint P e c '' monoclinicHalfGrid S
  | .orthorhombic =>
      ∃ (P : M3) (a d c : ℝ) (S : Set OrthoParity), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
          (cpgRealSet 7 = (fun Q : M3 => P * Q * Pᵀ) ''
            latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) ∧
          0 < a ∧ 0 < d ∧ 0 < c ∧
          (S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
            orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC) ∧
          ∀ x y z : ℝ, cubicFramePoint P (a * x) (d * y) (c * z) ∈ Submodule.span ℤ (Set.range b) ↔
            ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
              x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2
  | .rhombohedral =>
      ∃ (P : M3) (u v c : ℝ) (s : ℤ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
          0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧ (s = 1 ∨ s = -1) ∧
          (Submodule.span ℤ (Set.range b) : Set E3) =
            (fun p : HexTriple => rhombohedralHexFramePoint P (trigonalTripleCoordinates u v c p)) ''
              hexCentered s
  | .tetragonal =>
      ∃ (p q w : E3) (S : Set OrthoParity),
          0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = 0 ∧
          0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧ (S = orthoP ∨ S = orthoI) ∧
          ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
            ∃ (i j k : ℤ) (r : OrthoParity), r ∈ S ∧
              x = ((i : ℝ) + orthoHalf r.1) • p + ((j : ℝ) + orthoHalf r.2.1) • q +
                ((k : ℝ) + orthoHalf r.2.2) • w
  | .hexagonal =>
      ∃ p q w : E3, 0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = -(⟪p, p⟫ / 2) ∧
          0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧
          ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ i j k : ℤ,
            x = (i : ℝ) • p + (j : ℝ) • q + (k : ℝ) • w
  | .cubic =>
      ∃! S : Set OrthoParity, CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S

/-- Each rank-three lattice belongs to exactly one system by holohedry order and admits a
conventional cell of that system. This is an actual geometric refinement of the order labels. -/
theorem lattice_conventional_exhaustion (b : Module.Basis (Fin 3) ℝ E3) :
    ∃! s : LatticeSystem,
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = s.holohedryOrder ∧
        ConventionalCellRealization b s := by
  obtain ⟨s, hs, hUnique⟩ := existsUnique_latticeSystem b
  refine ⟨s, ⟨hs, ?_⟩, fun t ht => hUnique t ht.1⟩
  cases s with
  | triclinic => exact triclinic_conventional_cell_of_order2 b hs
  | monoclinic => exact monoclinic_conventional_cell_of_order4 b hs
  | orthorhombic => exact orthorhombic_conventional_cell_of_order8 b hs
  | rhombohedral => exact rhombohedral_conventional_cell_of_order12 b hs
  | tetragonal => exact tetragonal_conventional_cell_of_order16 b hs
  | hexagonal => exact primitive_hexagonal_conventional_cell_of_order24 b hs
  | cubic => exact cubic_conventional_centering_existsUnique b hs

end Coelestis.SolidState
