import CoelestisStatements.SolidState.CubicHolohedryConventionalCell
import CoelestisStatements.SolidState.TetragonalConventionalNormalizationAssembly
import CoelestisStatements.SolidState.OrthorhombicConventionalNormalizationAssembly

/-!
# Orthorhombic conventional cell of an order-eight lattice (SS-11)

Central inversion leaves `mmm` and `4/m` among the order-eight representatives.
The quarter-turn in `4/m` yields a square primitive or body-centred cell. Such a
cell necessarily admits a vertical reflection, which fixes its axis and has
determinant −1. Every determinant −1 element of `4/m` reverses that axis.
Thus `mmm` supplies the actual lattice frame. Its three independent coordinate
reflections and primitive pure periods give P, I, F or one of the orientations
of C by orthorhombic centring.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- An actual rank-three lattice with eight isometries has an `mmm` frame that realizes
its orthorhombic conventional cell with P, I, F or an axis presentation of C centring. -/
theorem orthorhombic_conventional_cell_of_order8 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃ (P : M3) (a d c : ℝ) (S : Set OrthoParity), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (cpgRealSet 7 = (fun Q : M3 => P * Q * Pᵀ) ''
        latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) ∧
      0 < a ∧ 0 < d ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
        orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC) ∧
      ∀ x y z : ℝ, cubicFramePoint P (a * x) (d * y) (c * z) ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  sorry

end Coelestis.SolidState
