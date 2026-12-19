import Coelestis.ManyBody.FermionicPairingCoordinates

set_option autoImplicit false
open Matrix
namespace Coelestis.ManyBody

example : (1 : Matrix (Fin 1) (Fin 1) ℂ) * 0 = 0 := by simp

example : (0 : Matrix (Fin 1) (Fin 1) ℂ).det = 0 := by
  apply fermionic_pairing_det_zero_of_odd 1 0 1 <;> simp

end Coelestis.ManyBody
