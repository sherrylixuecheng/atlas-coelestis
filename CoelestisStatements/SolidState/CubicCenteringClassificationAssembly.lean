import CoelestisStatements.SolidState.CubicHolohedryConventionalCell
import CoelestisStatements.SolidState.CubicCenteringSimilarity

/-!
# Existence and uniqueness of the cubic centring type (SS-11)

A conventional cubic cell realizes the lattice in doubly scaled Cartesian coordinates.
Any two such coordinate descriptions of the same lattice are related by the linear
similarity obtained by changing orthonormal frames and dividing the scales. Its
shortest shell determines the centring type. For a rank-three lattice with 48
isometries, the order-48 conventional-cell theorem supplies a realization.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Realization of a cubic centring type in an orthonormal conventional frame with side length `a`.
The integer-coordinate grid uses half that length as its unit. -/
def CubicConventionalCentering (L : Submodule ℤ E3) (S : Set OrthoParity) : Prop :=
  (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
  ∃ (P : M3) (a : ℝ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < a ∧
    ∀ x y z : ℝ, cubicFramePoint P ((a / 2) * x) ((a / 2) * y) ((a / 2) * z) ∈ L ↔
      (x, y, z) ∈ cubicDoubledGrid S

/-- Changing an orthonormal conventional frame and positive cell scale does not change the
centring type of a lattice. -/
theorem cubic_conventional_centering_unique (L : Submodule ℤ E3) (S T : Set OrthoParity)
    (hS : CubicConventionalCentering L S) (hT : CubicConventionalCentering L T) : S = T := by
  sorry

/-- A rank-three lattice with 48 isometries realizes exactly one of P, I and F. -/
theorem cubic_conventional_centering_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48) :
    ∃! S : Set OrthoParity, CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S := by
  sorry

end Coelestis.SolidState
