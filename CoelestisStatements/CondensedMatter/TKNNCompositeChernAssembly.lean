import CoelestisStatements.SolidElectronic.WannierTimeReversalFlux

/-!
# CD-12 · Chern integrality for a composite occupied projector

A twice continuously differentiable rectangular orthonormal frame gives the
occupied projector on a momentum square of side 2π. Opposite edges are
identified by differentiable unitary matrices with supplied differentiable real
determinant phase lifts. The projector trace curvature integrates to 2π times
an integer, even when a basis of individual isolated occupied bands is unavailable.

We use the positive imaginary-part convention for the trace connection. The
counterclockwise boundary gives the right-edge determinant phase increment
minus the top-edge increment. The two corner identifications make this
difference an integer multiple of 2π. Equality of the occupied projectors on opposite edges
also suffices: it determines the transition matrices from the overlaps of the
two frames, and their determinants have differentiable phase lifts. A smooth
frame on the square is still supplied.
-/

set_option autoImplicit false

open MeasureTheory Coelestis.SolidElectronic
open scoped Matrix

namespace Coelestis.CondensedMatter

local notation "τ" => (2 * Real.pi)

/-- The integrated trace curvature is 2π times the determinant winding of
the unitary transition matrices, with the right-edge increment taken positively. -/
theorem tknn_composite_projector_flux_integer {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (Gx Gy : ℝ → Matrix r r ℂ) (α β : ℝ → ℝ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hGx : ∀ i j, ContDiff ℝ 1 (fun y => Gx y i j))
    (hGy : ∀ i j, ContDiff ℝ 1 (fun x => Gy x i j))
    (hUnitX : ∀ y, (Gx y)ᴴ * Gx y = 1)
    (hUnitY : ∀ x, (Gy x)ᴴ * Gy x = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y, U (τ, y) = U (0, y) * Gx y)
    (hTop : ∀ x, U (x, τ) = U (x, 0) * Gy x)
    (hDetX : ∀ y, (Gx y).det = Complex.exp ((α y : ℂ) * Complex.I))
    (hDetY : ∀ x, (Gy x).det = Complex.exp ((β x : ℂ) * Complex.I)) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) (x, y)) =
        τ * C ∧
      (α τ - α 0) - (β τ - β 0) = τ * C := by
  sorry

/-- A smooth orthonormal frame for an edge-periodic projector gives integer total
projector curvature. The unitary edge transitions and their phase lifts follow
from the projector edge equalities. -/
theorem tknn_composite_periodic_projector_flux_integer {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hPeriodicX : ∀ y, U (τ, y) * (U (τ, y))ᴴ = U (0, y) * (U (0, y))ᴴ)
    (hPeriodicY : ∀ x, U (x, τ) * (U (x, τ))ᴴ = U (x, 0) * (U (x, 0))ᴴ) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) (x, y)) =
        τ * C := by
  sorry

end Coelestis.CondensedMatter
