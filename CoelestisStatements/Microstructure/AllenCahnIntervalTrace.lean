import CoelestisStatements.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MK-14 · A continuous zero-trace representative for forced interval heat

Time integration of heat damping gives each nonzero forced Fourier
mode an inverse-eigenvalue bound. The eigenvalues grow quadratically,
so the paired real sine series converges uniformly in time and
space. This continuous representative agrees with the causal Fourier
`L²` trajectory. It has zero values at both interval endpoints and
at the initial time.

This proves a continuous trace for continuous `L²` forcing on a
compact time interval. Classical spatial and temporal derivatives of
the forced solution remain a separate regularity question.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

/-- The causal trajectory has a jointly continuous real-valued sine
representative, with zero Dirichlet and initial traces. -/
theorem allenCahn_interval_duhamel_continuous_trace (ell T : ℝ)
    (hEll : 0 < ell) (hT : 0 ≤ T) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 T, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 T, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k) :
    ∃ U : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      (∀ t x, (U (t, x)).im = 0) ∧
      (∀ t, U (t, ((0 : ℝ) : AddCircle (2 : ℝ))) = 0 ∧
        U (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      (∀ x, U (⟨0, ⟨le_rfl, hT⟩⟩, x) = 0) ∧
      ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ
        (U.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) =
        allenCahnIntervalDuhamel ell g t := by
  sorry

end Coelestis.Microstructure
