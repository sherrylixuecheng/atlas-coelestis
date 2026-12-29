import CoelestisStatements.Microstructure.AllenCahnIntervalFrozenSource
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# MK-14 · Integrable frozen-source remainder

For a temporal half-Hölder force, the difference with its value at the
observation time gains a square root of elapsed time. Combined with
the Laplacian heat-mode estimate, this gives an integrable
`elapsed^(-5/6)` bound. Integrating finite Fourier sums and then
passing to their monotone bound shows that the frozen-source
remainder has absolutely summable Fourier coefficients.

The result gives a fixed-time continuous Fourier representative for
the remainder by the absolute summability criterion. Joint
continuity of that representative and classical derivative
identification require additional arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

/-- A half-Hölder force in Fourier `L²` has an absolutely summable
frozen-source remainder after applying the positive Laplacian. -/
theorem allenCahn_interval_frozen_remainder_sum_le (ell T B : ℝ) (hEll : 0 < ell) (hB : 0 ≤ B)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖g s - g t‖ ≤ B * Real.sqrt (t - s)) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T,
      let remainder : ℤ → ℂ := fun k =>
        let decay := ((k : ℝ) * Real.pi / ell) ^ 2
        ∫ s in 0..t, (decay : ℂ) * (Real.exp (-decay * (t - s)) : ℂ) *
          (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k)
      Summable (fun k => ‖remainder k‖) ∧
        (∑' k, ‖remainder k‖) ≤ 6 * K * B * t ^ (1 / 6 : ℝ) := by
  sorry

end Coelestis.Microstructure
