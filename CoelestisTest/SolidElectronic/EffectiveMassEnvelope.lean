import Coelestis.SolidElectronic.EffectiveMassEnvelope

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- A single retained nonzero mode receives the expected kinetic and scalar potential shifts. -/
example :
    envelopeAction (fun _ : Unit => 2) (envelopeDispersion 1 2) (fun _ => 3)
      (fun _ _ => 1) (fun _ => 1) () = 8 := by
  norm_num [envelopeAction, envelopeDispersion]

/-- Exact quadratic dispersion and a constant overlap realize the bound with zero error. -/
example :
    ‖envelopeAction (fun _ : Unit => 2) (envelopeDispersion 1 2) (fun _ => 3)
      (fun _ _ => 1) (fun _ => 1) () - 8‖ ≤ 0 := by
  have h := norm_effectiveMassEnvelope_residual_le (fun _ : Unit => 2) (envelopeDispersion 1 2)
    (fun _ => 3) (fun _ _ => 1) (fun _ => 1) 1 2 8 0 (fun _ => 0)
    (fun _ => by norm_num [envelopeAction, envelopeDispersion])
    (fun _ => by simp) (fun _ _ => by simp) ()
  simpa using h

end Coelestis.SolidElectronic
