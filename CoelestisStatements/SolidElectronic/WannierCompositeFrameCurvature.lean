import CoelestisStatements.SolidElectronic.WannierContinuousChernObstruction
import CoelestisStatements.SolidElectronic.WannierTimeReversalFlux

/-!
# BS-15 · Trace curvature of a composite Bloch frame

The columns of a rectangular matrix U form an orthonormal frame for the
occupied projector P = U Uᴴ. Differentiated orthonormality gives
Uᴴ ∂U + (∂U)ᴴ U = 0. The trace of P times the commutator of its
derivatives then equals the trace of the antisymmetrized product of
the frame derivatives, because the frame-connection commutator has
zero trace. For a C² frame on a two-dimensional momentum cell this
is the curl of the trace Berry connection. A frame matching on
opposite edges therefore forces zero integrated projector curvature.

The orbital and occupied dimensions are finite and arbitrary. Constructing
a frame from zero Chern numbers and deriving exponential localization
from a continuum Hamiltonian are separate steps.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The trace of the projector derivative commutator is the antisymmetric
trace of the frame derivatives. -/
theorem wannier_composite_projector_trace {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (U V W : Matrix n r ℂ) (hIso : Uᴴ * U = 1)
    (hV : Vᴴ * U + Uᴴ * V = 0) (hW : Wᴴ * U + Uᴴ * W = 0) :
    Matrix.trace ((U * Uᴴ) *
      ((V * Uᴴ + U * Vᴴ) * (W * Uᴴ + U * Wᴴ) -
        (W * Uᴴ + U * Wᴴ) * (V * Uᴴ + U * Vᴴ))) =
      Matrix.trace (Vᴴ * W - Wᴴ * V) := by
  sorry

/-- The projector trace curvature equals the curl of the trace Berry
connection formed by summing the occupied columns. -/
theorem wannier_composite_projector_curvature_eq_curl {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1) (k : ℝ × ℝ) :
    wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) k =
      berryConnectionCurl
        (berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) (1, 0))
        (berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) (0, 1)) k := by
  sorry

/-- A smooth composite frame matching on opposite edges forces zero
continuum projector curvature flux through the momentum cell. -/
theorem wannier_composite_periodic_projector_flux_zero {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (a b : ℝ × ℝ) (hab : a ≤ b)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hEdgesX : ∀ y, U (a.1, y) = U (b.1, y))
    (hEdgesY : ∀ x, U (x, a.2) = U (x, b.2)) :
    IntegrableOn (wannierProjectorTraceCurvature
      (fun q => U q * (U q)ᴴ) (1, 0) (0, 1)) (Icc a b) ∧
      (∫ k in Icc a b,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) k) = 0 := by
  sorry

end Coelestis.SolidElectronic
