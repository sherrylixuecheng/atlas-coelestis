import CoelestisStatements.SolidElectronic.WannierHilbertLocalization
import Mathlib.LinearAlgebra.Trace

/-!
# BS-15 · Intrinsic curvature of a finite-rank Hilbert projector

The trace is taken on the occupied range, so the ambient Hilbert space need not
be finite dimensional. The curvature comparison uses the trace of the connection
difference for mutually inverse maps on the occupied ranges.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*,
Phys. Rev. Lett. 98 (2007), 046402, equations (4)–(6),
doi:10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

/-- Trace of the ambient operator after compression to the occupied range by the
projector itself. For an orthogonal projector this is the occupied trace of
the operator in an orthonormal frame. -/
def wannierOccupiedTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P C : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ P.toLinearMap.range
    (P.toLinearMap.rangeRestrict.comp (C.toLinearMap.comp P.toLinearMap.range.subtype))

/-- Intrinsic real curvature, expressed as the imaginary part of the occupied
trace of the commutator of the Cartesian derivatives. -/
def wannierHilbertTraceCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X → E →L[ℂ] E) (u v x : X) : ℝ :=
  (wannierOccupiedTrace (P x)
    (fderiv ℝ P x u * fderiv ℝ P x v - fderiv ℝ P x v * fderiv ℝ P x u)).im

/-- Trace of the connection change determined by the fiber maps. -/
def wannierCompressionConnectionDifference {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E) (v x : ℝ × ℝ) : ℝ :=
  (LinearMap.trace ℂ W ((A x).comp (fderiv ℝ B x v)).toLinearMap).im

/-- Cyclicity identifies the intrinsic trace with the ambient trace in a
finite-dimensional realization of the occupied range. -/
theorem wannier_occupied_trace_transport {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P C : E →L[ℂ] E) [FiniteDimensional ℂ P.toLinearMap.range]
    (A : E →L[ℂ] W) (B : W →L[ℂ] E)
    (hBA : B.comp A = P) (hAP : A.comp P = A) (hPB : P.comp B = B) :
    wannierOccupiedTrace P C = LinearMap.trace ℂ W (A.comp (C.comp B)).toLinearMap := by
  sorry

/-- The ordinary operator trace curvature of the finite realization differs from
the intrinsic occupied trace curvature by an exact form. The hypotheses specify
the two smooth, inverse fiber maps on the two projector ranges. -/
theorem wannier_hilbert_curvature_transport {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P : ℝ × ℝ → E →L[ℂ] E) (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ k, (B k).comp (A k) = P k)
    (hAP : ∀ k, (A k).comp (P k) = A k) (hPB : ∀ k, (P k).comp (B k) = B k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range) (x : ℝ × ℝ) :
    let Q (k : ℝ × ℝ) := (A k).comp (B k)
    let S := fderiv ℝ Q x (1, 0)
    let T := fderiv ℝ Q x (0, 1)
    wannierHilbertTraceCurvature P (1, 0) (0, 1) x -
      (LinearMap.trace ℂ W (Q x * (S * T - T * S)).toLinearMap).im =
      berryConnectionCurl (wannierCompressionConnectionDifference A B (1, 0))
        (wannierCompressionConnectionDifference A B (0, 1)) x := by
  sorry

/-- On the unit two-torus, a smooth finite realization by periodic fiber
maps preserves the full numerical curvature flux. This applies to a face
of a periodic three-dimensional projector. -/
theorem wannier_hilbert_periodic_flux_transport {E W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ W)
    (P : ℝ × ℝ → E →L[ℂ] E) (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ k, (B k).comp (A k) = P k)
    (hAP : ∀ k, (A k).comp (P k) = A k) (hPB : ∀ k, (P k).comp (B k) = B k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range)
    (hAx : Function.Periodic A (1, 0)) (hAy : Function.Periodic A (0, 1))
    (hBx : Function.Periodic B (1, 0)) (hBy : Function.Periodic B (0, 1)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) k) =
      ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
        wannierProjectorTraceCurvature
          (fun p => LinearMap.toMatrixOrthonormal b ((A p).comp (B p)).toLinearMap)
          (1, 0) (0, 1) k := by
  sorry

end

end Coelestis.SolidElectronic
