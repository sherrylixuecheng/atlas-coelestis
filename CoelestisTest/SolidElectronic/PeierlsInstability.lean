import Coelestis.SolidElectronic.PeierlsInstability

/-!
A single gap-centre level dimerizes, and a single level at full dispersion does not.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic

/-- One level at the gap centre. -/
example : dimerRingEnergy (fun _ : Fin 1 => 0) (fun _ => 1) 1 1 1 <
    dimerRingEnergy (fun _ : Fin 1 => 0) (fun _ => 1) 1 1 0 :=
  dimerRing_unstable one_pos 0 rfl (by norm_num) one_pos (by norm_num)

/-- One level away from the gap centre with stiffness three. -/
example : dimerRingEnergy (fun _ : Fin 1 => 1) (fun _ => 1) 1 3 0 <
    dimerRingEnergy (fun _ : Fin 1 => 1) (fun _ => 1) 1 3 1 :=
  dimerRing_stable one_pos (fun _ => one_ne_zero) (by norm_num) one_ne_zero

end Coelestis.SolidElectronic.Test
