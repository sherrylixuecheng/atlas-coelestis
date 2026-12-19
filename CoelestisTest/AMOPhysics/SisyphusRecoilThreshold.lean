import Coelestis.AMOPhysics.SisyphusRecoilThreshold

set_option autoImplicit false

namespace Coelestis.AMOPhysics

example :
    ((3 / 4 : ℝ) * 1 / 3 + 1 / 3) / (3 / 3) < 3 / 2 ↔
      (1 : ℝ) + 4 * 3 / 9 < 2 * 3 := by
  convert sisyphus_recoil_modified_threshold 1 1 1 3 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

end Coelestis.AMOPhysics
