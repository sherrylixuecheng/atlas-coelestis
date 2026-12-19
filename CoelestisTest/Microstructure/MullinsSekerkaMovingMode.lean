import Coelestis.Microstructure.MullinsSekerkaMovingMode

/-! MK-12 · A growing quadrupole at radius 15 for unit driving and capillarity. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example :
    0 < deriv (mullinsSekerkaMovingVelocity 1 1 1 15 1 1 0 (-6) 0 (fun _ => 0)) 0 := by
  have h := (mullinsSekerka_moving_velocity_linearization 1 1 1 15 1 1 0 (-6) 0
    (by norm_num) (by norm_num) (fun _ => 0) (by fun_prop) rfl).deriv
  rw [h, mullinsSekerkaModeGrowth_factor _ _ _ _ _ (by norm_num)]
  norm_num [mullinsSekerkaModeFactor]

end Coelestis.Microstructure
