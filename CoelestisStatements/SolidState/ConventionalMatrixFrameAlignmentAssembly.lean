import CoelestisStatements.SolidState.IntegralArithmeticConjugacyAssembly
import CoelestisStatements.SolidState.CubicHolohedryConventionalCell

/-!
# Full conventional frame action alignment (SS-11)

The Cartesian holohedry table determines the actual isometry action. Starting
from a frame that orthogonally conjugates that table to a standard matrix
representative, an additional real coordinate change yields the same
normalized full actions whenever it normalizes the standard table. This
allows conventional basis lengths and oblique in-plane coordinates to be
included in the physical frame without changing its prescribed group.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- An actual Cartesian holohedry transported through its table frame and a
table-normalizing conventional coordinate change has exactly the prescribed full actions. -/
theorem conventional_matrix_frame_actions (L : Submodule ℤ E3) (P A : M3)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hA : IsUnit A.det) (G : Set M3)
    (hTable : G = (fun R : M3 => P * R * Pᵀ) '' latticeIsometryCartesianSet L)
    (hNorm : (fun R : M3 => A * R * A⁻¹) '' G = G)
    (F : V3 ≃ₗ[ℝ] E3)
    (hF : ∀ x : V3, F x = (cartesian).equivFun.symm (Pᵀ *ᵥ (A *ᵥ x))) :
    conjugatedLatticeAction F '' matrixLatticeActions G = actualLatticeActions L := by
  sorry

end Coelestis.SolidState
