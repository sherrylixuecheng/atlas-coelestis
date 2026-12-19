import Coelestis.Plasma.VlasovUnboundedVelocityWork

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

example : (∫ v : ℝ, v ^ 2 / 2 * 0) = -(∫ v : ℝ, v * 0) :=
  vlasov_velocity_moment_parts (fun _ => 0) (fun _ => 0)
    (fun v => hasDerivAt_const v 0) (by simp) (by simp) (by simp)
    (by simp)

end CoelestisTest.Plasma
