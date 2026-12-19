import PaulTrap3D.ReconfigurableD4h
import Mathlib.Tactic

/-!
# Analytic mixed derivatives of the D4h potential (EL-50)

Differentiate each gradient component of the fixed D4h quartic in the two
other coordinate directions. The six actual derivatives agree in symmetric
pairs and with the imported off-diagonal Hessian polynomials.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open PaulTrap3D

/-- The off-diagonal D4h Hessian entries are actual mixed partial derivatives in both orders. -/
theorem d4h_mixed_hessian (a b x y z : ℝ) :
    HasDerivAt (fun t => gradX a b x t z) (hessXY a x y) y ∧
    HasDerivAt (fun t => gradY a b t y z) (hessXY a x y) x ∧
    HasDerivAt (fun t => gradX a b x y t) (hessXZ a x z) z ∧
    HasDerivAt (fun t => gradZ a b t y z) (hessXZ a x z) x ∧
    HasDerivAt (fun t => gradY a b x y t) (hessYZ a y z) z ∧
    HasDerivAt (fun t => gradZ a b x t z) (hessYZ a y z) y := by
  sorry

end Coelestis.Electromagnetism
