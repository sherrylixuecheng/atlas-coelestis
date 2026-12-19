import Coelestis.Plasma.VlasovCharacteristicSupport

set_option autoImplicit false

open Coelestis.Plasma

example : ‖(3 : ℝ) * 2 - (3 : ℝ) * 0‖ ≤ 3 * 2 :=
  vlasov_velocity_displacement (fun s => 3 * s) (fun _ => 3) 3 2
    (by norm_num) (fun s _ => by simpa using (hasDerivAt_id' s).const_mul 3)
    (fun _ _ => by norm_num)
