import CoelestisStatements.SolidState.PointGroupFrames
import CoelestisStatements.SolidState.SellingHolohedry
import CoelestisStatements.SolidState.CubicConventionalCell

/-!
# Order-48 lattice holohedry and the cubic conventional cell (SS-11)

For a rank-three lattice in Euclidean three-space, the matrices of its
lattice isometries in an orthonormal basis form a crystallographic point
group. Integrality in its lattice basis is a consequence of preservation
of the lattice. The sole order-48 point-group representative is
`m-3m`, whose coordinate reflections and axis cycle give a cubic frame.
The conventional-cell result then exhausts the primitive, body-centred
and face-centred possibilities in this frame.

The crystallographic labels and centring cosets follow International Tables
for Crystallography, Vol. A, §§1.3.2.4 and 1.3.4.4.3.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Matrices of the full lattice isometry group in standard orthonormal coordinates. -/
noncomputable def latticeIsometryCartesianSet (L : Submodule ℤ E3) : Set M3 :=
  Set.range fun f : LatticeIsometry L =>
    LinearMap.toMatrix cartesianBasis cartesianBasis f.val.toLinearMap

/-- The point with coordinates `(x,y,z)` in the frame that sends original
Cartesian coordinates to new coordinates by applying `P`. -/
noncomputable def cubicFramePoint (P : M3) (x y z : ℝ) : E3 :=
  (cartesianBasis).equivFun.symm (Pᵀ *ᵥ ![x, y, z])

/-- An actual rank-three lattice holohedry, expressed in Cartesian coordinates,
is orthogonally conjugate to a unique crystallographic point-group representative. -/
theorem lattice_isometry_cartesian_classification (b : Module.Basis (Fin 3) ℝ E3)
    [Finite (LatticeIsometry (Submodule.span ℤ (Set.range b)))] :
    ∃! k : Fin 32, CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b)))
      (cpgRealSet k) := by
  sorry

/-- A full rank-three lattice with 48 isometries admits a cubic orthogonal
frame, and in that frame its points are exactly the conventional translates
of the primitive, body-centred or face-centred cosets. -/
theorem cubic_cell_of_lattice_isometry_card (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48) :
    ∃ (P : M3) (a : ℝ) (S : Set OrthoParity),
      P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < a ∧
      (∀ t : ℝ, cubicFramePoint P t 0 0 ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ n : ℤ, t = a * n) ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
      (∀ x y z : ℝ, cubicFramePoint P x y z ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = a * (i + orthoHalf u.1) ∧
          y = a * (j + orthoHalf u.2.1) ∧
          z = a * (k + orthoHalf u.2.2)) := by
  sorry

end Coelestis.SolidState
