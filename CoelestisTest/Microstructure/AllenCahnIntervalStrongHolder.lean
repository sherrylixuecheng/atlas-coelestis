import Coelestis.Microstructure.AllenCahnIntervalStrongHolder

/-! MK-14 · A constant unit Fourier force satisfies a concrete temporal bound. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set AddCircle PDE.Analysis.Fourier.SineSeries

example : ‖allenCahnIntervalDuhamel 1 (fun _ => AddCircle.fourierBasis (1 : ℤ)) 1‖ ≤ 9 := by
  let g : ℝ → AllenCahnIntervalL2 := fun _ => AddCircle.fourierBasis (1 : ℤ)
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, ‖g r‖ ≤ 1 := by
    intro r hr
    exact ((AddCircle.fourierBasis (T := (2 : ℝ))).orthonormal.norm_eq_one (1 : ℤ)).le
  have h := allenCahn_interval_duhamel_three_quarter_holder 1 1 1 g continuous_const (by norm_num) hG
    0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num) (by norm_num)
  have hZero : allenCahnIntervalDuhamel 1 g 0 = 0 :=
    (allenCahn_interval_duhamel_continuous 1 1 g continuous_const).2
  norm_num [hZero] at h
  exact h

end Coelestis.Microstructure
