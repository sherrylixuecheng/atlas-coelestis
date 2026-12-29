import CoelestisStatements.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MK-14 · Frozen-source cancellation for interval heat

Freezing the force at the observation time separates the Laplacian
of the causal heat response into a constant-source contribution and
an integral of temporal differences. In the period-two Fourier
representation, the Laplacian heat multiplier maps `L²` data to an
absolutely summable mode series with a bound of order
`elapsed^(-4/3)`. The proof uses the summable
`|k|^(-4/3)` weight and Cauchy–Schwarz.

With a half-Hölder force this multiplier estimate gives an integrable
`elapsed^(-5/6)` majorant for the frozen remainder. The construction
here records the exact modal cancellation and the spatial smoothing
estimate. Classical regularity additionally uses the inverse
Fourier representation of the frozen term and the time derivative.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

local notation "heatDecay" => fun ell : ℝ => fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2

/-- Freezing the source at time `t` gives the exact cancellation
formula for the positive Laplacian multiplier applied to the response. -/
theorem allenCahn_interval_duhamel_frozen_mode (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    let decay := heatDecay ell k
    (decay : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k =
      (1 - (Real.exp (-decay * t) : ℂ)) * allenCahnIntervalFourier (g t) k +
        ∫ s in 0..t, (decay : ℂ) * (Real.exp (-decay * (t - s)) : ℂ) *
          (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k) := by
  sorry

/-- Laplacian-damped Fourier coordinates are absolutely summable.
The smoothing loses a power `4/3` of the positive elapsed time. -/
theorem allenCahn_interval_heat_laplacian_sum_le (ell : ℝ) (hEll : 0 < ell) :
    ∃ K ≥ 0, ∀ elapsed > 0, ∀ f : AllenCahnIntervalL2,
      let a : ℤ → ℝ := fun k =>
        heatDecay ell k * Real.exp (-heatDecay ell k * elapsed) * ‖allenCahnIntervalFourier f k‖
      Summable a ∧ ∑' k, a k ≤ K / elapsed ^ (4 / 3 : ℝ) * ‖f‖ := by
  sorry

end Coelestis.Microstructure
