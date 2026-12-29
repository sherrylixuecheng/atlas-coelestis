import CoelestisStatements.SolidElectronic.WannierIntrinsicLocalization
import CoelestisStatements.SolidElectronic.WannierHilbertFiniteReduction

/-!
# BS-15 · Bloch gauge and intrinsic face flux

The occupied curvature has the same face integral before and after a
Bloch trivialization whose reciprocal transformations are constant on
the fibers. A common finite realization produces the same compressed
projector in both gauges. Twisted periodicity cancels in the trace of
the connection difference, so its curl has zero cell integral.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (4)–(6),
doi:10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory Set
open scoped Topology ContDiff Classical

noncomputable section

/-- Composition of complex continuous linear maps is smooth in real face
coordinates when the two operator families are smooth. -/
lemma wannier_operator_comp_contDiff {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : ℝ × ℝ → V →L[ℂ] W} {B : ℝ × ℝ → U →L[ℂ] V}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    ContDiff ℝ 2 (fun k => (A k).comp (B k)) := by
  sorry

/-- Intrinsic curvature flux is invariant under a reciprocal change of
Bloch gauge with constant gluing maps. The same finite compression of the
periodic projector realizes both occupied bundles on the face. -/
theorem wannier_bloch_gauge_face_flux_of_compression {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P Q : ℝ × ℝ → E →L[ℂ] E)
    (U V : ℝ × ℝ → E →L[ℂ] E)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hInv : ∀ x, (U x).comp (V x) = 1 ∧ (V x).comp (U x) = 1)
    (hGauge : ∀ x, P x = (V x).comp ((Q x).comp (U x)))
    (hTwist : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ S T : E →L[ℂ] E,
      S.comp T = 1 ∧ (∀ x, U (x + t) = (U x).comp S) ∧ (∀ x, V (x + t) = T.comp (V x)))
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ x, (B x).comp (A x) = Q x)
    (hAQ : ∀ x, (A x).comp (Q x) = A x) (hQB : ∀ x, (Q x).comp (B x) = B x)
    (hAPer : ∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic A t)
    (hBPer : ∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic B t)
    (hFinP : ∀ x, FiniteDimensional ℂ (P x).toLinearMap.range)
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  sorry

/-- A smooth periodic finite-rank Hilbert projector admits smooth periodic
finite compression maps, with an orthogonal projector on their target. -/
theorem wannier_periodic_hilbert_face_compression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Q : ℝ × ℝ → E →L[ℂ] E) (hQ : ContDiff ℝ 2 Q)
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E),
        ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧
        (∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic A t) ∧
        (∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic B t) ∧
        ∀ x, (B x).comp (A x) = Q x ∧ (A x).comp (Q x) = A x ∧
          (Q x).comp (B x) = B x ∧ IsSelfAdjoint ((A x).comp (B x)) := by
  sorry

/-- A smooth reciprocal Bloch gauge preserves the integrated occupied trace
curvature on a unit-period face. A common finite compression is constructed
from norm continuity and finite rank of the periodic orthogonal projectors. -/
theorem wannier_bloch_gauge_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q : ℝ × ℝ → E →L[ℂ] E) (U V : ℝ × ℝ → E →L[ℂ] E)
    (hQ : ContDiff ℝ 2 Q) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hInv : ∀ x, (U x).comp (V x) = 1 ∧ (V x).comp (U x) = 1)
    (hGauge : ∀ x, P x = (V x).comp ((Q x).comp (U x)))
    (hTwist : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ S T : E →L[ℂ] E,
      S.comp T = 1 ∧ (∀ x, U (x + t) = (U x).comp S) ∧ (∀ x, V (x + t) = T.comp (V x)))
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinP : ∀ x, FiniteDimensional ℂ (P x).toLinearMap.range)
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  sorry

/-- The face-flux equality for the usual Bloch-phase interface: an invertible
phase, the conjugated periodic projector, and a reciprocal translation that
the phase trivializes. Smoothness and covariance of the inverse follow. -/
theorem wannier_bloch_phase_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q U : ℝ × ℝ → E →L[ℂ] E)
    (hQ : ContDiff ℝ 2 Q) (hU : ContDiff ℝ 2 U)
    (hUnit : ∀ x, IsUnit (U x))
    (hGauge : ∀ x, Q x = U x * P x * Ring.inverse (U x))
    (hTriv : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ T : E ≃L[ℂ] E,
      ∀ x, U (x + t) * T.toContinuousLinearMap = U x)
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  sorry

end

end Coelestis.SolidElectronic
