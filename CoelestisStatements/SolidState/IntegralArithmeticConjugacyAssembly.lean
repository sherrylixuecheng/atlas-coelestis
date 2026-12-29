import CoelestisStatements.SolidState.LatticeArithmeticFrameTransportAssembly
import CoelestisStatements.SolidState.BravaisExactRepresentativeAssembly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Actual lattice arithmetic equivalence and integral matrix conjugacy (SS-11)

In real coordinates, function conjugacy of the full linear action is
equivalent to matrix conjugacy. In primitive integer lattice coordinates, a
real matrix carries the integer grid onto itself exactly when it comes from
a unimodular integer matrix. Together these identify the arithmetic relation
on actual Euclidean lattices with integral conjugacy of the full primitive
basis holohedry representations.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- The actions of a Cartesian coordinate matrix table, viewed as functions. -/
def matrixLatticeActions (G : Set M3) : Set (V3 → V3) :=
  (fun A : M3 => fun x : V3 => A *ᵥ x) '' G

/-- The complete actual holohedry in the real coordinates of a primitive basis. -/
noncomputable def primitiveBasisHolohedry (b : Basis3) : Set M3 :=
  Set.range (fun f : LatticeIsometry (Submodule.span ℤ (Set.range b)) =>
    LinearMap.toMatrix b b f.val.toLinearMap)

/-- In Cartesian coordinates, arithmetic equivalence of grids with prescribed full
actions is equivalent to preserving the grid and conjugating the matrix tables. -/
theorem linear_lattice_arithmetic_equiv_matrix_iff (S T : Set V3) (G H : Set M3) :
    LinearLatticeArithmeticEquiv S T (matrixLatticeActions G) (matrixLatticeActions H) ↔
      ∃ A : M3, IsUnit A.det ∧ (fun x : V3 => A *ᵥ x) '' S = T ∧
        (fun R : M3 => A * R * A⁻¹) '' G = H := by
  sorry

/-- A nonsingular real matrix preserves the integer grid exactly when it is the cast
of a unimodular integer matrix. -/
theorem matrix_integer_grid_equiv_iff (A : M3) (hA : IsUnit A.det) :
    (fun x : V3 => A *ᵥ x) '' conventionalIntegerGrid = conventionalIntegerGrid ↔
      ∃ M : Z3, IsUnit M.det ∧ cpgCast M = A := by
  sorry

/-- Physical arithmetic equivalence in actual rank-three lattices is precisely
conjugacy of their full primitive-basis holohedries by a unimodular integer matrix. -/
theorem actual_lattice_arithmetic_equiv_integral_iff (b c : Basis3) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
      ∃ M : Z3, IsUnit M.det ∧
        (fun R : M3 => cpgCast M * R * (cpgCast M)⁻¹) '' primitiveBasisHolohedry b =
          primitiveBasisHolohedry c := by
  sorry

/-- The full primitive-basis matrix representation is exactly the cast of
the integral Gram stabilizer. -/
theorem primitive_basis_holohedry_eq_integral_gram (b : Basis3)
    (G : M3) (hG : IsUnit G.det) (hGram : RealBasisHasGram b G) :
    primitiveBasisHolohedry b =
      cpgCast '' {M : Z3 | (cpgCast M)ᵀ * G * cpgCast M = G} := by
  sorry

/-- Primitive hexagonal bases with any positive basal and axial squared lengths give the
same arithmetic type. Their verified exact integral Gram tables are identical. -/
theorem primitive_hexagonal_gram_models_same_arithmetic_type (b c : Basis3)
    (A C D E : ℝ) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (hb : RealBasisHasGram b (primitiveHexagonalGram A C))
    (hc : RealBasisHasGram c (primitiveHexagonalGram D E)) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  sorry

end Coelestis.SolidState
