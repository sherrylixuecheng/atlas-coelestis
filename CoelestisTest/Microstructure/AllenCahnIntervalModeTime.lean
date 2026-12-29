import Coelestis.Microstructure.AllenCahnIntervalModeTime

/-! MK-14 · A nonzero unit Fourier force is the initial modal time derivative. -/

set_option autoImplicit false

open Set AddCircle

namespace Coelestis.Microstructure

example : HasDerivWithinAt
    (fun t => allenCahnIntervalFourier
      (allenCahnIntervalDuhamel 1 (fun _ => AddCircle.fourierBasis (1 : ℤ)) t) (1 : ℤ))
    (1 : ℂ) (Ici 0) 0 := by
  let g : ℝ → AllenCahnIntervalL2 := fun _ => AddCircle.fourierBasis (1 : ℤ)
  have h := allenCahn_interval_duhamel_mode_hasDerivWithinAt 1 0 le_rfl g continuous_const 1
  have hZero : allenCahnIntervalDuhamel 1 g 0 = 0 :=
    (allenCahn_interval_duhamel_continuous 1 1 g continuous_const).2
  have hInitial : allenCahnIntervalFourier (g 0) (1 : ℤ) = 1 := by
    change AddCircle.fourierBasis.repr (AddCircle.fourierBasis (1 : ℤ)) (1 : ℤ) = 1
    rw [HilbertBasis.repr_self, lp.single_apply_self]
  have hFourierZero : allenCahnIntervalFourier 0 (1 : ℤ) = 0 := by
    simp [allenCahnIntervalFourier]
  change HasDerivWithinAt (fun t => allenCahnIntervalFourier (allenCahnIntervalDuhamel 1 g t) 1)
    (allenCahnIntervalFourier (g 0) 1 -
      ((((1 : ℤ) : ℝ) * Real.pi / 1) ^ 2 : ℝ) * allenCahnIntervalFourier
        (allenCahnIntervalDuhamel 1 g 0) 1) (Ici 0) 0 at h
  simpa only [hZero, hFourierZero, hInitial, mul_zero, sub_zero] using h

end Coelestis.Microstructure
