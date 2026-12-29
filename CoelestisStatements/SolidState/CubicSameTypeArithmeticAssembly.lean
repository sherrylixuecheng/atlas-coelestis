import CoelestisStatements.SolidState.LatticeArithmeticFrameTransportAssembly
import CoelestisStatements.SolidState.CubicCenteringClassificationAssembly
import CoelestisStatements.SolidState.TetragonalCubicExampleRealizationAssembly

/-!
# Cubic same-type arithmetic equivalence (SS-11)

A similarity carrying a lattice onto a second lattice conjugates their full
linear isometry groups. In cubic conventional coordinates, the same centring
type gives identical doubled grids. The two orthonormal frames and their
positive scalar lengths therefore give a lattice similarity and hence an
actual arithmetic equivalence.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Triple" => (ℝ × ℝ × ℝ)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- A real linear similarity of actual lattices yields arithmetic equivalence, including
conjugation of their full isometry groups. -/
theorem actual_lattice_arithmetic_equiv_similarity (L K : Submodule ℤ E3)
    (e : E3 ≃ₗ[ℝ] E3) (s : ℝ) (hs : 0 < s)
    (hScale : ∀ x y, ⟪e x, e y⟫ = s * ⟪x, y⟫)
    (hImage : e '' (L : Set E3) = (K : Set E3)) :
    ActualLatticeArithmeticEquiv L K := by
  sorry

/-- A cubic conventional cell supplies a conformal coordinate frame whose exact
normalized lattice is its doubled centring grid. -/
theorem cubic_conventional_conformal_frame (L : Submodule ℤ E3) (S : Set OrthoParity)
    (h : CubicConventionalCentering L S) :
    ∃ (F : V3 ≃ₗ[ℝ] E3) (s : ℝ), 0 < s ∧
      F '' (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3) ∧
      ∀ x y : V3, ⟪F x, F y⟫ = s * (y ⬝ᵥ x) := by
  sorry

/-- Any two actual lattices with the same P, I, or F cubic conventional centring
are arithmetically equivalent, allowing different orientations and positive cell scales. -/
theorem cubic_same_centering_arithmetic_equiv (L K : Submodule ℤ E3) (S : Set OrthoParity)
    (hL : CubicConventionalCentering L S) (hK : CubicConventionalCentering K S) :
    ActualLatticeArithmeticEquiv L K := by
  sorry

end Coelestis.SolidState
