import CoelestisStatements.Microstructure.AllenCahnIntervalTemporalHolder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# MK-14 · Three-quarter time Hölder regularity of the interval heat response

The delayed heat increment has both a uniform bound and a bound by
increment length divided by elapsed time. Their interpolation gives an
integrable power of elapsed time. The resulting three-quarter
time Hölder estimate is strong enough for a summable spatial Fourier
majorant in the frozen-source argument. The constant may depend on the
time interval and the source bound.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

/-- A bounded continuous force gives a Fourier (L^2) causal response
with time Hölder exponent three quarters. -/
theorem allenCahn_interval_duhamel_three_quarter_holder (ell T C : ℝ)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hC : 0 ≤ C)
    (hBound : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ C) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell g s‖ ≤
        9 * C * T ^ (1 / 4 : ℝ) * (t - s) ^ (3 / 4 : ℝ) := by
  sorry

end Coelestis.Microstructure
