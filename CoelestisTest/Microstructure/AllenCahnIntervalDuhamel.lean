import Coelestis.Microstructure.AllenCahnIntervalDuhamel

/-! MK-14 · Bounds for the response to a constant unit Fourier force. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open AddCircle MeasureTheory PDE.Analysis.Fourier.SineSeries
open scoped ENNReal

example : allenCahnIntervalDuhamel 1 (fun _ => AddCircle.fourierBasis (1 : ℤ)) 0 = 0 :=
  (allenCahn_interval_duhamel_continuous 1 1 _ continuous_const).2

example : ‖allenCahnIntervalDuhamel 1 (fun _ => AddCircle.fourierBasis (1 : ℤ)) 1‖ ≤ 1 := by
  have h := allenCahn_interval_duhamel_sub_le 1 1 1 (by norm_num)
    (fun _ => AddCircle.fourierBasis (1 : ℤ)) (fun _ => 0)
    continuous_const continuous_const (by
      intro s hs
      simpa only [sub_zero] using
        ((AddCircle.fourierBasis (T := (2 : ℝ))).orthonormal.norm_eq_one (1 : ℤ)).le)
  have hZero : allenCahnIntervalDuhamel 1 (fun _ => 0) 1 = 0 := by
    unfold allenCahnIntervalDuhamel allenCahnIntervalHeat
    have hz (s : ℝ) : HeatEquation.spectralHeatEvolution AddCircle.fourierBasis
        (fun k : ℤ => ((k : ℝ) * Real.pi / 1) ^ 2) (fun _ => sq_nonneg _)
        (0 : AllenCahnIntervalL2) (1 - s).toNNReal = 0 := by
      apply AddCircle.fourierBasis.repr.injective
      ext k
      simp [HeatEquation.spectralHeatEvolution_repr]
    simp only [hz, intervalIntegral.integral_zero]
  simpa only [hZero, sub_zero, mul_one] using h

end Coelestis.Microstructure
