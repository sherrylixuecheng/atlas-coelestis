import CoelestisStatements.Microstructure.AllenCahnAnnulusL2Source
import CoelestisStatements.Microstructure.AllenCahnIntervalOddIsometry
import CoelestisStatements.Microstructure.AllenCahnIntervalTrace
import PDE.Analysis.Fourier.SineSeries.IntervalRestriction

/-!
# MK-14 · Mild solution with the actual clipped annular source

Restrict the circle state to the positive normalized interval and take
its real part. Apply the actual clipped radial source on interval
equivalence classes, then extend it oddly back to the circle. The
restriction is bounded and the odd extension is an isometry. This gives
a concrete globally Lipschitz force on Fourier `L²` and a short-time
solution of the causal integral equation, with a continuous
correction that is zero at the boundaries and initially zero.

The conclusion is about the mild clipped equation. Classical
differentiability, removing clipping by the classical maximum
principle, and a solution family on a common positive time interval
are further inputs to the radial sharp-interface comparison.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Coelestis.Microstructure

/-- Bounded restriction of Fourier states to their real positive half. -/
noncomputable def allenCahnRealPositiveRestriction :
    AllenCahnIntervalL2 →L[ℝ] AllenCahnRealIntervalL2 :=
  (Complex.reCLM.compLpL 2 (volume.restrict (Ioc (0 : ℝ) 1))).comp circleIntervalRestriction

/-- The actual clipped radial source gives a short-time mild correction
with jointly continuous zero Dirichlet and initial traces. -/
theorem allenCahn_annulus_actual_mild_solution (ε m M a b T : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a < b) (hM : 0 ≤ M) (hε : 0 < ε) (hT : 0 < T)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f)))
    (hShort : T *
      (((|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
        ‖allenCahnRealPositiveRestriction‖₊ : ℝ≥0) : ℝ) < 1) :
    ∃ (N : AllenCahnIntervalL2 → AllenCahnIntervalL2)
      (v : C(Icc (0 : ℝ) T, AllenCahnIntervalL2))
      (V : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ)),
      (∀ q, allenCahnRealPositiveRestriction (N q) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y)
          (allenCahnRealPositiveRestriction q y)) ∧
      (∀ t, allenCahnIntervalOddReal (v t)) ∧
      (∀ t, v t = allenCahnIntervalDuhamel (b - a) (fun s => N (v (projIcc 0 T hT.le s))) t) ∧
      (∀ t x, (V (t, x)).im = 0) ∧
      (∀ t, V (t, ((0 : ℝ) : AddCircle (2 : ℝ))) = 0 ∧
        V (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      (∀ x, V (⟨0, ⟨le_rfl, hT.le⟩⟩, x) = 0) ∧
      ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ
        (V.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) = v t := by
  sorry

end Coelestis.Microstructure
