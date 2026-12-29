import Coelestis.Microstructure.AllenCahnIntervalOddIsometry

/-! MK-14 · A unit constant on the positive interval has unit norm after odd reflection. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal

example : ‖oddIntervalL2 (fun _ => (1 : ℝ)) (memLp_const 1)‖ = 1 := by
  rw [allenCahn_odd_interval_norm, Lp.norm_toLp, eLpNorm_const' _ (by norm_num) (by norm_num)]
  norm_num [Measure.restrict_apply, Real.volume_Ioc]

end Coelestis.Microstructure
