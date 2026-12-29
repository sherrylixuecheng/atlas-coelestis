import CoelestisStatements.SolidState.ConventionalGridCoordinateConversionAssembly

/-!
# Exact cubic examples in conventional arithmetic frames (SS-11)

A basis with unit Gram is an orthonormal coordinate frame. Aligning its
coordinate matrix with the physical Cartesian basis yields the orthogonal
frame required by the cubic conventional-cell contract. For the exact
primitive example the half-period unit rescales the doubled P grid. For
the exact centred examples the supplied doubled I or F grid already uses
the chosen coordinate unit. Each example therefore satisfies its specified
cubic conventional type and has the full order-forty-eight holohedry.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- A unit-Gram frame and the exact doubled lattice grid give a cubic conventional
cell with the specified positive cell side length and centring. -/
theorem cubic_centering_of_unit_gram_grid (L : Submodule ℤ E3) (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (d : Basis3) (hd : RealBasisHasGram d 1) (a : ℝ) (ha : 0 < a)
    (hGrid : (fun x : V3 => d.equivFun.symm ((a / 2 : ℝ) • x)) ''
      (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3)) :
    CubicConventionalCentering L S := by
  sorry

/-- All three specified cubic conventional centring types occur in actual order-48 lattices. -/
theorem cubic_conventional_labels_realized (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF) :
    ∃ b : Basis3, Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48 ∧
      CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S := by
  sorry

end Coelestis.SolidState
