import Coelestis.AMOPhysics.GrossPitaevskiiDensityMix

set_option autoImplicit false
namespace Coelestis.AMOPhysics

example : gpDensityMix (fun _ => 1) (fun _ => 1) 0 = 1 := by norm_num [gpDensityMix]

example : gpDensityMix (fun _ => 0) (fun _ => 0) 1 = 0 := by simp [gpDensityMix]

end Coelestis.AMOPhysics


open Coelestis.AMOPhysics

-- Unequal amplitudes 1 and 7: the mixed amplitude is √((1 + 49)/2) = 5.
example : gpDensityMix (fun _ => 1) (fun _ => 7) 0 = 5 := by
  rw [gpDensityMix, show ((1 : ℝ) ^ 2 + 7 ^ 2) / 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

-- u = id, v ≡ 7 at x = 1: the derivative formula gives (1·1 + 7·0)/(2·5) = 1/10.
example : HasDerivAt (gpDensityMix id (fun _ => 7)) (1 / 10) 1 := by
  have h := gp_density_mix_hasDerivAt id (fun _ => 7) 1 1 0 (hasDerivAt_id 1)
    (hasDerivAt_const 1 7) (by norm_num)
  have hval : gpDensityMix id (fun _ => 7) 1 = 5 := by
    rw [gpDensityMix, show ((id 1 : ℝ) ^ 2 + 7 ^ 2) / 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hval] at h
  convert h using 1
  norm_num
