import Coelestis.SolidElectronic.EffectiveMassFibreProjection

open scoped InnerProductSpace
namespace Coelestis.SolidElectronic

example : envelopeAction (fun _ : Unit => 0) (fun _ => 2) (fun _ => 3)
    (fun _ _ => 1) (fun _ => 1) () = 5 := by
  norm_num [envelopeAction]

example : ⟪(1 : ℂ), Complex.I⟫_ℂ = Complex.I := by simp

end Coelestis.SolidElectronic
