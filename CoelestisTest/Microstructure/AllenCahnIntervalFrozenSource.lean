import Coelestis.Microstructure.AllenCahnIntervalFrozenSource

/-! MK-14 · Freezing a constant force leaves only the modal heat factor. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open AddCircle PDE.Analysis.Fourier.SineSeries
open scoped Interval

example :
    let f : AllenCahnIntervalL2 := AddCircle.fourierBasis (1 : ℤ)
    (Real.pi ^ 2 : ℂ) * allenCahnIntervalFourier
      (allenCahnIntervalDuhamel 1 (fun _ => f) 1) 1 =
      (1 - (Real.exp (-(Real.pi ^ 2)) : ℂ)) * allenCahnIntervalFourier f 1 := by
  let f : AllenCahnIntervalL2 := AddCircle.fourierBasis (1 : ℤ)
  have h := allenCahn_interval_duhamel_frozen_mode 1 1 (by norm_num) (fun _ => f) continuous_const 1
  norm_num at h
  simpa only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow] using h

end Coelestis.Microstructure
