import CoelestisStatements.Microstructure.AllenCahnIntervalMild
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# MK-14 · Exact norm of real odd interval extension

The normalized Haar measure on the period-two circle gives half the
Lebesgue norm-squared integral over a fundamental interval. The odd
reflection duplicates the positive-half integral, so these two factors
cancel. Odd extension is consequently an isometry from the real
unit-interval `L²` classes into the Fourier circle. Its Fourier
coordinates are those of the real odd sector used by the heat integral.

The proof concerns the measure-theoretic representation of the interval
and does not require values at either endpoint.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

local notation "PositiveIntervalL2" => Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))

/-- Odd extension of a real interval equivalence class to the Fourier circle. -/
noncomputable def allenCahnOddExtend (v : PositiveIntervalL2) : AllenCahnIntervalL2 :=
  oddIntervalL2 v (Lp.memLp v)

/-- The real interval norm is preserved exactly by odd extension
with normalized Haar measure on the period-two circle. -/
theorem allenCahn_odd_interval_norm (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ‖oddIntervalL2 g hg‖ = ‖hg.toLp g‖ := by
  sorry

/-- The odd-extension map on real interval classes preserves distances. -/
theorem allenCahn_odd_interval_isometry : Isometry allenCahnOddExtend := by
  sorry

/-- Odd extension of a real interval state supplies precisely the
Fourier symmetry required of inputs to the real sine evolution. -/
theorem allenCahn_odd_interval_sector (v : PositiveIntervalL2) :
    allenCahnIntervalOddReal (allenCahnOddExtend v) := by
  sorry

end Coelestis.Microstructure
