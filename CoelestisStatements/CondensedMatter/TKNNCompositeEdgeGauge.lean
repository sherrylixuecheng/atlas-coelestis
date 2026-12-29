import CoelestisStatements.SolidElectronic.WannierContinuousChernObstruction
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CD-12 · Determinant edge gauges of a composite Bloch frame

For a rectangular orthonormal occupied frame on a momentum cell, the trace
Berry connection uses the positive imaginary-part convention of BS-57. Along
opposite edges, an entrywise C¹ unitary transition matrix shifts the
tangential connection by the derivative of a supplied real phase lift of its
determinant. The product rule, cyclicity of trace and Jacobi's formula give the
shift. Integrating the determinant's angular velocity also constructs a
real phase lift for each C¹ unitary transition. The frame is supplied.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Coelestis.SolidElectronic
open scoped Matrix

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Trace Berry connection obtained by summing over orbital and occupied indices. -/
noncomputable def tknnCompositeConnection (U : ℝ × ℝ → Matrix n r ℂ)
    (v k : ℝ × ℝ) : ℝ :=
  berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) v k

/-- The right-minus-left tangential connection shift is the determinant phase derivative. -/
theorem tknn_composite_right_connection_shift (U : ℝ × ℝ → Matrix n r ℂ)
    (G : ℝ → Matrix r r ℂ) (α : ℝ → ℝ) (τ : ℝ)
    (hU : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hOrth : ∀ k, (U k)ᴴ * U k = 1)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1)
    (hα : ContDiff ℝ 1 α)
    (hSeam : ∀ t, U (τ, t) = U (0, t) * G t)
    (hDet : ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I)) (y : ℝ) :
    tknnCompositeConnection U (0, 1) (τ, y) -
      tknnCompositeConnection U (0, 1) (0, y) = deriv α y := by
  sorry

/-- The top-minus-bottom tangential connection shift is the determinant phase derivative. -/
theorem tknn_composite_top_connection_shift (U : ℝ × ℝ → Matrix n r ℂ)
    (G : ℝ → Matrix r r ℂ) (α : ℝ → ℝ) (τ : ℝ)
    (hU : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hOrth : ∀ k, (U k)ᴴ * U k = 1)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1)
    (hα : ContDiff ℝ 1 α)
    (hSeam : ∀ t, U (t, τ) = U (t, 0) * G t)
    (hDet : ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I)) (x : ℝ) :
    tknnCompositeConnection U (1, 0) (x, τ) -
      tknnCompositeConnection U (1, 0) (x, 0) = deriv α x := by
  sorry

/-- A C¹ unitary matrix path has a global C¹ real lift of its determinant phase. -/
theorem tknn_composite_det_phase_lift (G : ℝ → Matrix r r ℂ)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I) := by
  sorry

end Coelestis.CondensedMatter
