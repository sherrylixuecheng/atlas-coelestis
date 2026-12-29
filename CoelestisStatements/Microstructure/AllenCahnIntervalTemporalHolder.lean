import CoelestisStatements.Microstructure.AllenCahnIntervalDuhamel

/-!
# MK-14 · Temporal Hölder estimate for the forced heat response

For a positive elapsed heat time, the increment of a damped mode is
bounded by the increment length divided by the elapsed time. The same
operator bound holds in Fourier `L²`. Split the earlier part of the
causal integral one square root of the increment before its endpoint.
Use the operator bound on the older part and the ordinary contraction
bound on the near part. This gives temporal Hölder exponent one half
for bounded continuous forcing.

The estimate holds for all Fourier `L²` states. For the actual
annular mild solution, the Lipschitz constant of the clipped radial
force transfers this time regularity to the forcing history. A
frozen-source argument is still needed for classical derivatives.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

/-- After positive elapsed heat time, a further time increment is
bounded in operator norm by its length divided by the elapsed time. -/
theorem allenCahn_interval_heat_time_increment_le (ell elapsed delta : ℝ)
    (hElapsed : 0 < elapsed) (hDelta : 0 ≤ delta) (v : AllenCahnIntervalL2) :
    ‖allenCahnIntervalHeat ell (elapsed + delta) v - allenCahnIntervalHeat ell elapsed v‖ ≤
      (delta / elapsed) * ‖v‖ := by
  sorry

/-- On a compact nonnegative time interval, bounded continuous forcing
gives a one-half Hölder continuous causal response in Fourier `L²`. -/
theorem allenCahn_interval_duhamel_half_holder (ell T C : ℝ)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hC : 0 ≤ C)
    (hBound : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ C) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s‖ ≤
        C * (T + 2 + Real.sqrt T) * Real.sqrt (t - s) := by
  sorry

end Coelestis.Microstructure
