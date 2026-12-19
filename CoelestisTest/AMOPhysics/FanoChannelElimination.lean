import Coelestis.AMOPhysics.FanoChannelElimination

set_option autoImplicit false
namespace Coelestis.AMOPhysics

example : fanoChannelShift (fun _ : Unit => 0) (fun _ => 1) Complex.I = -Complex.I := by
  simp [fanoChannelShift, div_eq_mul_inv, Complex.inv_I]

example : fanoChannelShift (fun _ : Unit => 0) (fun _ => 0) 2 = 0 := by
  simp [fanoChannelShift]

end Coelestis.AMOPhysics
