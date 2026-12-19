import Coelestis.Astrophysics.IncompressiblePressureTOV

set_option autoImplicit false

namespace Coelestis.Astrophysics

open GeneralRelativity

private def regularSphere : IncompressibleSphere :=
  ⟨5, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : 1 / 3 < regularSphere.cosChia ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < regularSphere.Ra := by
  have hCos : regularSphere.cosChia = 4 / 5 := by
    unfold IncompressibleSphere.cosChia
    change Real.sqrt (1 - (3 : ℝ) ^ 2 / 5 ^ 2) = 4 / 5
    rw [show 1 - (3 : ℝ) ^ 2 / 5 ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hCos]
  norm_num [regularSphere]

example : regularSphere.pressure regularSphere.chia = 0 := regularSphere.pressure_chia

end Coelestis.Astrophysics
